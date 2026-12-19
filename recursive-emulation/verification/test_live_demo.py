"""Finite tests of the recursive Live demo. Run with assertions enabled."""
from itertools import product

from live_demo import (BITS, INCREMENT, MUL, N, S, START, TAGS, U, V, Snapshot, Term,
                       bits, carry_result, compile_seed, inspect_calls, library, live_tag, load,
                       scan, serialize, stream)

SAMPLE = (1, 1, 0)
# Alternate between two positions, complementing each visited bit.
BOUNCE = (((1, 1, 1), (1, 0, 1)), ((0, 1, 0), (0, 0, 0)))


def original(table, word, count):
    """Ordinary 2-stack interpreter. Called only after both S runs."""
    control, focus, other = START, word, ()
    trace = [(control, focus, other)]
    for _ in range(count):
        q, right = control
        new, y, move = table[q][focus[0] if focus else 0]
        focus = focus[1:]
        if right != move:
            focus, other = other, focus
        other = (y,) + other
        control = (new, move)
        trace.append((control, focus, other))
    return trace


def seed_from_edges(table, word):
    encoded = serialize(compile_seed(table, word))
    seed, _, _ = load(encoded)
    assert serialize(seed) == encoded
    return seed


def replay(table, word, steps, rounds=10000):
    seed = seed_from_edges(table, word)
    results = []
    for outer in (False, True):
        # Restart from the root separately for each observer.
        tags = stream(Snapshot(seed, rounds, outer), steps)
        calls = inspect_calls(Snapshot(seed, rounds, outer), steps)
        results.append((tags, calls))
    assert results[0] == results[1]
    tags, calls = results[0]
    assert calls == original(table, word, steps)
    assert len(tags) == len(calls) == steps + 1
    for (_, control, x, end), (expected, _, stack) in zip(tags, calls):
        assert (control, x, end) == (expected, stack[0] if stack else None, len(stack) < 2)
    return tuple(tag[2] for tag in tags[1:])


def literal(t, outer):
    """Eager whole-tree cross-check, using the literal S pattern."""
    if t.normal:
        return t
    l, x = t.l, t.r
    if l is not S and l.l is not S and l.l.l is S:
        a, b = l.l.r, l.r
        if outer or (a.normal and b.normal and x.normal):
            return Term(Term(a, x), Term(b, x))
    return Term(literal(l, outer), literal(x, outer))


def compare(t, view):
    """Structural equality, with no pruning and a shortcut for identical trees."""
    v = view.open()
    assert v.color == t.color
    if v is t and (v.normal or view.age == 0):
        return
    assert (t is S) == (v is S)
    compare(t.l, view.child(False))
    compare(t.r, view.child(True))


def eager_check(seed):
    assert len(MUL) == 35 and all(len(row) == 35 for row in MUL)
    assert all(MUL[34][x] == 34 for x in range(35))
    assert all(MUL[MUL[0][x]][y] != 34 for x in range(35) for y in range(35))
    # A nested pair of redexes distinguishes the two strategies.
    p = Term(Term(S, S), S)
    dual = Term(p, Term(p, S))
    assert Snapshot(dual, 1, False).open().l is p
    assert Snapshot(dual, 1, True).open().l is not p
    for outer in (False, True):
        t = seed
        for n in range(23):
            compare(t, Snapshot(seed, n, outer))
            t = literal(t, outer)
    print("Both schedules agree with literal whole-tree sweeps through round 22.")


def off_port(seed, outer):
    """Independent diagnostic. Only this test deliberately changes port depths."""
    root = Snapshot(seed, 10000, outer)
    tab = library(root.route("RRRRL")).route("L")
    ubank = scan(tab, V)
    good, bad = (TAGS.index(("base", START, x, 0)) for x in (1, 0))

    def inspect(row, depth):
        addr = "R" * row + "L" + ("R" + U) * depth + "LRRL"
        leaf = ubank.route(addr)
        return leaf and live_tag(leaf.route("LLRLLL"))

    assert (good, bad) == (76, 74)
    assert inspect(good, N + 1) == ("straight", (0, 1), 0, 1)
    assert inspect(bad, N + 1) is None
    assert inspect(bad, N + 1 + good - bad) == ("straight", (1, 1), 1, 1)


def check():
    if not __debug__:
        raise RuntimeError("Run this test without -O")
    assert len(set(TAGS)) == N == 150
    seed = seed_from_edges(INCREMENT, SAMPLE)
    eager_check(seed)
    same = ((0, 0, 1), (0, 1, 1))
    looping = seed_from_edges((same, same), SAMPLE)
    for outer in (False, True):
        off_port(seed, outer)
        assert carry_result(Snapshot(seed, 7014, outer)) is None
        assert carry_result(Snapshot(seed, 7015, outer)) == (0, 0, 1)
        assert carry_result(Snapshot(looping, 10000, outer)) is None
        # Regression checks at the boundaries of alarm visibility.
        for n, k in enumerate((186, 2560, 4750, 7015, 9168)):
            assert len(stream(Snapshot(seed, k-1, outer), n)) == n
            assert len(stream(Snapshot(seed, k, outer), n)) == n+1
    print("Both schedules expose the five alarms at rounds 186, 2560, 4750, 7015, 9168.")
    print("Carry clears at round 7015. No carry-clear signal on the loop test at round 10000.")
    print("Both schedules block row 74 at depth 151 and expose it at depth 153.")
    print("Input and output use least-significant-first order.")
    for word in product(BITS, repeat=3):
        value = int(bits(word)[::-1], 2)
        out = replay(INCREMENT, word, 4)
        assert int(bits(out)[::-1], 2) == value + 1
        print(f"{bits(word)} -> {bits(out)}    {value} + 1 = {value+1}")
    assert replay(INCREMENT, (), 1) == (1,)
    print("Empty tape -> 1")
    out = replay(BOUNCE, SAMPLE, 4)
    assert out == (0, 0, 1, 1)
    print(f"Direction changes on the second table, writes {bits(out)}")
    print("All 94 tape snapshots match the separate interpreter under both schedules.")


if __name__ == "__main__":
    check()
