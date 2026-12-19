"""Finite boundary checks for SWEEP_BOUND.md. Run from the demo directory."""
from live_demo import (EMPTY, INCREMENT, N, START, TAGS, ZERO, Snapshot, compile_seed,
                       inspect_calls, stream)

# All three machines have two states and two symbols. LEFT_RIGHT begins
# with two reversals, then follows a turn record back to a base record.
LEFT_RIGHT = (((1, 0, 0), (1, 0, 0)), ((1, 0, 1), (1, 1, 1)))
RETURN = (((1, 1, 1), (0, 0, 1)), ((1, 1, 0), (1, 0, 0)))


def predict(table, word):
    """Compute proposed first-visible rounds using only source descriptors."""
    sentinel = (ZERO, None, None)
    a = b = (EMPTY, None, None)
    for i, x in enumerate(reversed(word)):
        a = (("base", START, x, i == 0), a, None)
    i = delay = lag = 0
    while True:
        r, s = TAGS.index(a[0]), TAGS.index(b[0])
        yield i, delay, lag, delay + 14 + 4*s
        q, right = b[0][1]
        new, y, move = table[q][a[0][2] or 0]
        turn = move != right
        updated = (("turn" if turn else "straight", (new, move), y,
                    a[0][3] if turn else b[0][2] is None), a, b)
        if turn:
            a = b
            follow, lag = 8, 5
        elif a[0][3]:
            a = sentinel
            follow, lag = 9 + 6*i, 5
        else:
            turns = 0
            while a[0][0] == "turn":
                turns += 1
                a = a[1]
            if a[0][0] == "base":
                a = a[1]
                follow, lag = 10 + 8*turns, 8
            else:
                assert a[0][0] == "straight"
                a = a[2]
                follow, lag = 16 + 8*turns, 3
        b = updated
        delay += 13*N + s + r + 47 + 6*i + follow
        i += 1


def check():
    if not __debug__:
        raise RuntimeError("Run this test without -O")
    for name, table, word, samples in (
        ("increment", INCREMENT, (1, 1, 0), (0, 1, 2, 3, 4)),
        ("left-right", LEFT_RIGHT, (1, 1, 0), (1, 3)),
        ("return", RETURN, (1, 1, 1, 0), (6,)),
    ):
        seed = compile_seed(table, word)
        for i, delay, lag, alarm in predict(table, word):
            if i not in samples:
                continue
            query = delay + lag
            print(name, i, "delay", delay, "query", query, "alarm", alarm, flush=True)
            assert i*(13*N+55) + 3*i*(i-1) <= delay <= i*(15*N+61) + 7*i*(i-1)
            for outer in (False, True):
                for observe, first in ((inspect_calls, query), (stream, alarm)):
                    if first:
                        assert len(observe(Snapshot(seed, first-1, outer), i)) == i
                    assert len(observe(Snapshot(seed, first, outer), i)) == i+1
            if i == max(samples):
                break
    print("All sampled boundaries agree with the formulas on both schedules.")


if __name__ == "__main__":
    check()
