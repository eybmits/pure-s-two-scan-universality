#!/usr/bin/env python3
"""Replay ordinary LO, a current-tree snapshot, and a real-time pushdown reader.

Run "python3 lo_demo.py 01" or "python3 lo_demo.py --test".
The example guest complements the last two bits. Missing bits read as zero.
The sample bypasses the universal loader and uses a small instruction table.
"""

import argparse

# Immutable binary trees. Sharing an operand never changes the other copy.
S = None
TAGS = {}
u = S
for letter in 'lmr01':
    TAGS[letter] = u
    u = S, u


def seed(data):
    def d(c):
        return ((S, S), TAGS[c])
    y = ((S, d('m')), d('r'))
    z = ((S, d('l')), y)
    for bit in reversed(data):
        z = d(bit), z
    return y, z  # The first contraction opens W(z).


def untag(t):
    # Reject immediately past the five unary shapes.
    for c in 'lmr01':
        if t is S:
            return c
        if t[0] is not S:
            break
        t = t[1]
    return ''


def pending(t):
    if t is not S and t[1] is not S and t[1][0] is not S:
        return untag(t[0])
    return ''


def snapshot(t):
    """Read the present tree only, in the order of SpineSnapshot.snapshot."""
    letters = []
    while t is not S:
        l, r = t
        if l is not S and l[0] is not S and l[0][0] is S:
            letters.append(pending(l[1]))
            break
        if r is not S:
            letters.append(pending(r[0]))
        t = l
    return ''.join(letters)


def contract(t):
    """One outermost-leftmost step. These seeds always have a head redex."""
    args = []
    while t is not S:
        t, r = t
        args.append(r)
    if len(args) < 3:
        raise ValueError('head normal form outside the demonstrated orbit')
    a, b, x = args.pop(), args.pop(), args.pop()
    signal = untag(b) if a is S else ''
    t = ((a, x), (b, x))
    for arg in reversed(args):
        t = t, arg
    return t, signal


# Ins rows are (operation, zero destination, one destination). None halts.
# Bits nearest the top come first. The right stack is filled in input order.
COMPLEMENT = (
    # Retain the last bit in control. Dump reverses the guest's output.
    ('popR', 1, 2), ('popR', 3, 4), ('popR', 5, 6),
    ('pushL1', 7, 7), ('pushL0', 7, 7),
    ('pushL1', 8, 8), ('pushL0', 8, 8),
    ('pushL1', None, None), ('pushL0', None, None),
)
START = ('enter', 0)
DONE = ('enter', 'done')


def guest(program, data):
    """Independent two-stack reference execution."""
    stacks = {'L': '', 'R': data[::-1]}
    pc = 0
    while pc is not None:
        op, zero, one = program[pc]
        if op.startswith('pop'):
            w = stacks[op[-1]]
            stacks[op[-1]] = w[1:]
            pc = one if w.startswith('1') else zero
        else:
            stacks[op[-2]] = op[-1] + stacks[op[-2]]
            pc = zero
    return stacks['L'][::-1]


def rule(program, q, zero, x):
    """SpineCompile.rule. Return new phase, counter change, top replacement."""
    if q[0] == 'enter':
        a = q[1]
        if a == 'clear':
            return ('enter', 'clear' if x else 'dump'), 0, ''
        if a == 'dump':
            if zero:
                return DONE, 0, x
            return ('divide', False, 'emit0', 'emit1'), -1, x
        if a == 'done' or a == len(program):
            return q, 0, x
        if a in ('emit0', 'emit1'):
            return ('enter', 'dump'), 0, a[-1] + x
        op, lo, hi = program[a]
        lo = 'clear' if lo is None else min(lo, len(program))
        hi = 'clear' if hi is None else min(hi, len(program))
        if op == 'popR':
            return ('enter', hi if x == '1' else lo), 0, ''
        if op.startswith('pushR'):
            return ('enter', lo), 0, op[-1] + x
        if op.startswith('pushL'):
            return ('push', op[-1], lo), 0, x
        if op == 'popL':
            if zero:
                return ('enter', lo), 0, x
            return ('divide', False, lo, hi), -1, x
    if q[0] == 'push':
        if zero:
            return ('restore', q[2]), 0, ('aa' if q[1] == '1' else 'a') + x
        return q, -1, 'aa' + x
    if q[0] == 'divide':
        _, odd, lo, hi = q
        if zero:
            return ('restore', hi if odd else lo), 0, x
        return ('divide', not odd, lo, hi), -1, ('a' if odd else '') + x
    if q[0] == 'restore':
        return (q, 1, '') if x == 'a' else (('enter', q[1]), 0, x)
    raise ValueError(q)


def counter_step(program, cfg):
    q, n, stack = cfg
    q, delta, w = rule(program, q, n == 0, stack[:1])
    return q, max(0, n + delta), w + stack[1:]


def transition(program, mode, e, top):
    """SpinePush.table. Only the signal, finite control and top are available."""
    a = mode[0]
    if e == 'm':
        if a == 'ready':
            return ('down', mode[1], top != 'c'), top
        return ('load',), top
    if e in '01':
        return mode, (e + top if a == 'load' else top)
    if a == 'down':
        if e == 'r' and top == 'c':
            return mode, ''
        _, q, zero = mode
        q, delta, w = rule(program, q, zero, top if top in ('0', '1', 'a') else '')
        delay = 1 if zero and delta == -1 else 1 - delta
        if e == 'r':
            return ('pad', q, delay), 'd' + w
        return ('up', q, delay), w
    if e == 'r':
        if a == 'pad':
            return mode, 'd' + top
        if a == 'up':
            if mode[2]:
                return ('up', mode[1], mode[2] - 1), top
            return mode, ('' if top == 'd' else 'c' + top)
        return mode, top
    if a == 'pad':
        return ('up', mode[1], mode[2]), top
    if a == 'up':
        return ('ready', mode[1]), top
    if a == 'wait':
        return ('ready', START), top
    return ('wait',), top


def tick(program, state, e):
    mode, stack = state
    if mode == ('ready', DONE) and not stack.startswith('c'):
        return state
    mode, w = transition(program, mode, e, stack[:1])
    return mode, w + stack[1:]


def replay(program, signals):
    state = (('init',), '')
    for e in signals:
        state = tick(program, state, e)
    return state


def display(state):
    mode, stack = state
    if mode == ('ready', DONE) and not stack.startswith('c'):
        # dump stored the left stack in reverse order.
        return ''.join(c for c in stack if c in '01')
    return None


def run(data, program=COMPLEMENT):
    """Only the checks and loop bound use the reference machines and timing."""
    if set(data) - set('01'):
        raise ValueError('input must be a binary word')
    expected = guest(program, data)
    t = seed(data)
    assert snapshot(t) == ''
    t, signal = contract(t)
    assert signal == snapshot(t) == ''
    state = (('init',), '')
    history = ''
    steps = 1
    ref = (START, 0, data[::-1])
    first = None
    for i in range(500):
        block = 'm' + 'r' * i + data + 'l' + 'r' * (i + 1) + data + 'l'
        before = len(history)
        for _ in range(4 * (i + len(data)) + 11):
            t, e = contract(t)
            steps += 1
            if e:
                history += e
                state = tick(program, state, e)
            # This independent scan includes pending half-wrappers.
            assert snapshot(t) == history, ('snapshot', steps)
            answer = display(state)
            if answer is not None:
                assert answer == expected, ('answer', steps, answer, expected)
                if first is None:
                    first = steps
                    assert replay(program, snapshot(t)) == state
        n = i + 1
        assert history[before:] == block, ('block', i)
        assert steps == 1 + 2*n*n + (4*len(data)+9)*n
        assert replay(program, snapshot(t)) == state, ('snapshot replay', i)
        if i:
            ref = counter_step(program, ref)
        q, count, cells = ref
        assert state == (('ready', q), 'c'*count + cells), ('counter', i)
        if q == DONE:
            assert first is not None and display(state) == expected
            # Verify persistence through the following block too.
            further = 4 * (n + len(data)) + 11
            for _ in range(further):
                t, e = contract(t)
                if e:
                    state = tick(program, state, e)
                    history += e
                assert snapshot(t) == history and display(state) == expected
            assert replay(program, snapshot(t)) == state
            return expected, first, steps + further, n + 1, len(history)
        assert first is None
    raise RuntimeError('demonstration exceeded 500 blocks')


def tests():
    for data, want in [('', '11'), ('0', '11'), ('1', '10'), ('00', '11'),
                       ('01', '10'), ('10', '01'), ('11', '00'), ('110', '01')]:
        assert run(data)[0] == want
    # Exercise left-stack pops, right-stack pushes and empty output too.
    p = (('pushL1', 1, 1), ('popL', None, 2), ('pushR0', None, None))
    assert run('01', p)[0] == ''
    print('9 cases passed. Every snapshot, block, counter state and output agreed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bits', nargs='?', default='01')
    parser.add_argument('--test', action='store_true')
    args = parser.parse_args()
    if args.test:
        tests()
    else:
        word, first, steps, blocks, signals = run(args.bits)
        print(f'Input {args.bits!r}  Output {word!r}  First display at LO step {first}')
        print(f'Checked {steps} single contractions, {signals} signals and {blocks} complete blocks.')
