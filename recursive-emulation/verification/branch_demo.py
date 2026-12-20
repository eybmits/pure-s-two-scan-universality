"""One raw S path for two binary choices. Python 3.10+ and no dependencies."""
from hashlib import sha256
from live_demo import (S, Term, Snapshot, compile_seed, serialize, load, read_call,
                       V, U, N, TO_CELL, TO_U, TO_V, library, pop, take)

# Two states, two symbols. Entries give new state, written symbol and direction.
LEFT = (((0, 0, 0), (1, 0, 0)), ((1, 1, 0), (0, 1, 1)))
RIGHT = (((1, 1, 1), (0, 1, 1)), ((0, 0, 1), (1, 0, 0)))


def encode(zero, one, data):
    def pair(a, b):
        return Term(Term(S, a), b)
    h = Term(S, S)
    return pair(pair(h, h), compile_seed(zero, data, second=one))


def port(t, segment):
    path = ("R" + segment) * (N + 1) + "LRRL"
    for _ in range(N):
        arm = t.route("L")
        if arm is None:
            return None
        ok = arm.route(path)
        if ok is not None:
            return ok
        t = t.route("R")
    return None


def prepare(t):
    lib = library(t.route("RRRRL"))
    t = lib and lib.route("L")
    for segment in (V, U):
        t = t and port(t, segment)
    return t


def finish(arm):
    installed = arm and arm.route("LLRL")
    if installed is None:
        return None
    i, payload = take(installed, (5, 6, 7))
    if i == 5:
        return payload.route(TO_CELL)
    if i == 6:
        lib = library(payload.route(TO_V))
        return lib and lib.route("R")
    if i == 7:
        return pop(payload.route(TO_U))
    return None


def trim(side):
    while side and side[-1] == 0:
        side = side[:-1]
    return side


def point(call):
    (state, right), focus, opposite = call
    head = (focus or (0,))[0]
    l, r = (opposite, focus[1:]) if right else (focus[1:], opposite)
    return state, trim(l), head, trim(r)


def image(t):
    """Read both children, with zero sweeps and no machine or action parameter."""
    header = t.l.r
    assert t.l.l is S and header.l.l is S
    assert all(x.l is S and x.r is S for x in (header.l.r, header.r))
    pending, result = [("", Snapshot(t.r, 0, False))], {}
    while pending:
        word, here = pending.pop()
        result[word] = point(read_call(here))
        joint = prepare(here)
        if joint is not None:
            for bit, side in (("0", "L"), ("1", "R")):
                child = finish(joint.route(side))
                if child is not None:
                    pending.append((word + bit, child))
    return result


def one_step(t):
    assert not t.normal
    if not t.l.normal:
        return Term(one_step(t.l), t.r)
    if not t.r.normal:
        return Term(t.l, one_step(t.r))
    assert t.redex
    return Term(Term(t.l.l.r, t.r), Term(t.l.r, t.r))


class Trace:
    def __init__(self):
        self.steps = 0
        self.last = self.before = None


class Slot:
    """One occurrence, with independent children below a protected fork."""
    __slots__ = "t", "left", "right", "trace"

    def __init__(self, t, trace):
        self.t, self.trace = t, trace
        self.left = self.right = None

    def contract(self):
        t, trace = self.t, self.trace
        assert self.left is self.right is None
        trace.steps += 1
        trace.before, trace.last = t, self
        self.t = one_step(t)
        verify_edge(t, self.t)

    def route(self, path):
        slot = self
        for direction in path:
            while slot.t is not S and slot.t.l.color != 34:
                if slot.t.normal:
                    return None
                slot.contract()
            if slot.t is S:
                return None
            if direction == "L":
                if slot.left is None:
                    slot.left = Slot(slot.t.l, slot.trace)
                slot = slot.left
            else:
                if slot.right is None:
                    slot.right = Slot(slot.t.r, slot.trace)
                slot = slot.right
        return slot

    def freeze(self):
        """Reassemble two complete immutable trees immediately around the last step."""
        todo, values = [(self, False)], []
        while todo:
            node, closing = todo.pop()
            if node is self.trace.last:
                values.append((self.trace.before, node.t))
            elif node.left is node.right is None:
                values.append((node.t, node.t))
            elif not closing:
                todo.append((node, True))
                if node.right:
                    todo.append((node.right, False))
                if node.left:
                    todo.append((node.left, False))
            else:
                r, v = values.pop() if node.right else (node.t.r, node.t.r)
                l, u = values.pop() if node.left else (node.t.l, node.t.l)
                a = Term(l, r)
                values.append((a, a if u is l and v is r else Term(u, v)))
        assert len(values) == 1
        return values[0]


def verify_edge(t, u):
    """Locate one changed occurrence, checking the unchanged sibling at each level."""
    depth = 0
    while True:
        assert t is not u and t is not S and u is not S
        if t.redex and u.l.l is t.l.l.r and u.l.r is t.r and u.r.l is t.l.r and u.r.r is t.r:
            return depth
        if t.l is u.l:
            t, u = t.r, u.r
        else:
            assert t.r is u.r
            t, u = t.l, u.l
        depth += 1


def schedule(root, side):
    joint = prepare(root)
    assert joint is not None
    result = finish(joint.route(side))
    assert result is not None
    return result



def expected(data, word):
    """Ordinary two-sided machine. Only the comparison calls this interpreter."""
    cells = dict(enumerate(data))
    q, head = 0, 0
    for bit in word:
        q, y, d = (LEFT, RIGHT)[int(bit)][q][cells.get(head, 0)]
        cells[head] = y
        head += 1 if d else -1
    low, high = min(cells), max(cells)
    l = tuple(cells.get(i, 0) for i in range(head - 1, low - 1, -1))
    r = tuple(cells.get(i, 0) for i in range(head + 1, high + 1))
    return q, trim(l), cells.get(head, 0), trim(r)


def demonstration():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data = (1, 0)
    raw = serialize(encode(LEFT, RIGHT, data))
    seed, leaves, count = load(raw)
    assert serialize(seed) == raw
    print(f"Seed: {leaves:,} S leaves, {count:,} application pairs")
    print("S-DAG-1 SHA-256", sha256(raw).hexdigest())
    trace = Trace()
    nodes = {"": Slot(seed.r, trace)}
    picture = image(seed)
    assert picture == {"": expected(data, "")}
    print("time  depth  word  (state, left, head, right)")
    print(0, "-", "root", picture[""])
    for w in ("1", "0", "10", "11", "01", "00", "101"):
        nodes[w] = schedule(nodes[w[:-1]], "LR"[int(w[-1])])
        t, u = nodes[""].freeze()
        source, target = Term(seed.l, t), Term(seed.l, u)
        depth = verify_edge(source, target)
        assert image(source) == picture
        picture = image(target)
        assert picture == {v: expected(data, v) for v in nodes}
        print(trace.steps, depth, w, picture[w])
    print("All seven single-contraction crossings and complete pictures agree.")


if __name__ == "__main__":
    demonstration()
