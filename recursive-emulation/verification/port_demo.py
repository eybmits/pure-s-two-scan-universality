"""Run a whole-tree S reduction for the single, three-row router in LiveRouter.
Only the representation shares subterms. All addresses are tree addresses.
The separate diagnostic scan deliberately bypasses the common port.
"""
from functools import cache
from pathlib import Path

MUL = [list(map(int, row.split())) for row in
       Path(__file__).with_name("head-algebra.txt").read_text().splitlines()]


class Term:
    def __init__(self, left=None, right=None):
        self.l, self.r = left, right
        if left is None:
            self.color, self.normal, self.root, self.size = 0, True, False, 1
        else:
            self.color = MUL[left.color][right.color]
            self.root = left.l is not None and left.l.l is S
            self.normal = not self.root and left.normal and right.normal
            self.size = left.size + right.size


S = Term()
app = cache(Term)


def pair(x, y):
    return app(app(S, x), y)


@cache
def sweep(t, outer):
    if t.normal:
        return t
    a, b = t.l, t.r
    if t.root and (outer or (a.normal and b.normal)):
        return app(app(a.l.r, b), app(a.r, b))
    return app(sweep(a, outer), sweep(b, outer))


def route(t, path):
    for side in path:
        if t.l is None or t.l.color != 34:
            return None
        t = t.r if side == "R" else t.l
    return t


lock = pair(pair(pair(pair(S, S), S), S), S)
cap = pair(lock, S)


def cell(cmd):
    return pair(app(S, cap), app(S, cmd))


def gate(active):
    return pair(app(S, cap) if active else S, app(S, cap))


def delay(n, x):
    for _ in range(n):
        x = pair(cap, x)
    return x


def build(n, key):
    # seg = [] and env = strip itself, a minimal instance of Present.
    env = cap
    cmds = [pair(cap, delay(i, S)) for i in range(n)]
    bank = lock
    for i in reversed(range(n)):
        env = pair(pair(cap, gate(i == key)), env)
        bank = pair(delay(n-i, cell(cmds[i])), bank)
    expected = [app(c, pair(cap, pair(c, env))) for c in cmds]
    return app(bank, env), expected


def common(t, n):
    # This function gets no key, commands, labels, or expected answers.
    return [route(t, "R"*i + "L" + "R"*(n+1) + "LRRL") for i in range(n)]


def check(n, key, outer):
    t, expected = build(n, key)
    first, seen, size = None, set(), t.size
    for tick in range(32):
        visible = common(t, n)
        live = [i for i, x in enumerate(visible) if x is not None]
        if live:
            assert live == [key]
            if first is None:
                assert visible[key] is expected[key]
                first = tick
        else:
            assert first is None
        # Diagnostic only. Try every depth, including those outside the interface.
        for i in range(n):
            for d in range(1, 2*n+2):
                v = route(t, "R"*i + "L" + "R"*d + "LRRL")
                if v is expected[i]:
                    seen.add((i, d))
        if first is not None and tick >= first+3 and len(seen) == n:
            assert seen == {(i, n-i+1+key) for i in range(n)}
            print("outer" if outer else "inner", "key", key, "seed leaves", size,
                  "first round", first, "common live rows", live,
                  "all (row,depth)", sorted(seen))
            return
        t = sweep(t, outer)
    raise AssertionError("Expected calls were not seen within the test horizon")


if __name__ == "__main__":
    for outer in [False, True]:
        for key in range(3):
            check(3, key, outer)
    print("All six whole-tree router cases passed.")

