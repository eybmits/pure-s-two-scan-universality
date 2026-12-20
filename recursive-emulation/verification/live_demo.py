"""Increment a binary integer using S alone. Run with Python 3.10+.

This reproduces the finite Live.input construction in the Lean code.
Every query starts at the original seed. See the accompanying notes on
how suspensions represent both children of protected forks.
"""
from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path

MUL = tuple(tuple(map(int, row.split())) for row in
            Path(__file__).with_name("head-algebra.txt").read_text().splitlines())


class Term:
    """An ordinary application or S. Cached attributes are computed bottom-up."""
    __slots__ = "l", "r", "normal", "redex", "color"

    def __init__(self, left=None, right=None):
        self.l, self.r = left, right
        if left is None:
            self.normal, self.redex, self.color = True, False, 0
        else:
            self.redex = left.l is not None and left.l.l is S
            self.normal = not self.redex and left.normal and right.normal
            self.color = MUL[left.color][right.color]


S = Term()


def sweep(t, outer):
    """One ordinary eager maximal parallel round. Never mutate a shared child."""
    if t.normal:
        return t
    l, r = t.l, t.r
    if t.redex and (outer or (l.normal and r.normal)):
        return Term(Term(l.l.r, r), Term(l.r, r))
    return Term(sweep(l, outer), sweep(r, outer))


class Snapshot:
    """Exact subtree at a given time, including portions outside all ports."""
    __slots__ = "term", "age", "outer"

    def __init__(self, term, age, outer):
        self.term, self.age, self.outer = term, age, outer

    def open(self):
        # A left child of color 34 stays 34 and never exposes a root
        # contraction here. Both subtrees receive *all* remaining rounds.
        t, k = self.term, self.age
        while k and not t.normal and t.l.color != 34:
            t = sweep(t, self.outer)
            k -= 1
        self.term, self.age = t, k
        return t

    def child(self, right):
        t = self.open()
        if t is S:
            raise ValueError("S has no children")
        return Snapshot(t.r if right else t.l, self.age, self.outer)

    def route(self, path):
        # Fuse child operations along a guarded address to avoid allocating
        # a Python object for every intermediate snapshot on a long wire.
        t, k = self.term, self.age
        for direction in path:
            while k and not t.normal and t.l.color != 34:
                t = sweep(t, self.outer)
                k -= 1
            if t is S or t.l.color != 34:
                return None
            t = t.r if direction == "R" else t.l
        return Snapshot(t, k, self.outer)


# Alphabet.tags for Bool states and Bool symbols. The two independent bank
# inputs are the opposite (V) and focus (U) tags, respectively.
V, U = "LLL", "RRRRLLRL"
KINDS = ("zero", "baseEmpty", "base", "straight", "turn")
BITS = (0, 1)
TAGS = tuple(product(KINDS, (None, *product(BITS, BITS)), (None, *BITS), BITS))
N = len(TAGS)
ZERO = ("zero", None, None, 1)
START = (0, 1)  # state 0, rightward
EMPTY = ("baseEmpty", START, None, 1)


def compile_seed(table, word, *, second=None):
    """Live.input, or Live.Branch.seed with two action tables if supplied."""
    app = cache(Term)

    def pair(a, b):
        return app(app(S, a), b)

    lock = pair(pair(pair(pair(S, S), S), S), S)
    cap = pair(lock, S)
    inner = app(S, app(S, cap))
    maker = pair(pair(app(S, S), inner), inner)

    def cell(t):
        return pair(app(S, cap), app(S, t))

    def feed(g, k):
        return pair(app(S, k), g)

    def gate(bit):
        return pair(app(S, cap) if bit else S, app(S, cap))

    def wire(segment, t):
        for d in reversed(segment):
            t = pair(cap, t) if d == 'R' else pair(t, cap)
        return t

    def strip(segment, bits):
        t = cap
        for bit in reversed(bits):
            t = pair(pair(cap, gate(bit)), wire(segment, t))
        return t

    @cache
    def head(tag, exhausted=False):
        base, straight, turn = (tag[0] in ("base", "baseEmpty"),
                                tag[0] == "straight", tag[0] == "turn")
        lamps = (base, not base, base, straight, turn, turn,
                 not turn and exhausted, not turn and not exhausted)
        mask = [i == tag for i in TAGS]
        marker = S
        for _ in range(TAGS.index(tag)):
            marker = app(S, marker)
        return pair(strip(V, mask), pair(strip(U, mask),
                    pair(strip("", lamps), app(S, marker))))

    @cache
    def pad(segment, cmd, count):
        if not count:
            return cell(cmd)
        return wire("R" + segment, pad(segment, cmd, count-1))

    @cache
    def bank(segment, commands):
        t = lock
        for count, cmd in enumerate(reversed(commands), 1):
            t = pair(pad(segment, cmd, count), t)
        return t

    @cache
    def leaf(i, j, side=0):
        if j[1] is None:
            tag = ZERO
        else:
            state, right = j[1]
            rows = second if side else table
            new, y, move = rows[state][i[2] or 0]
            turn = move != right
            tag = ("turn" if turn else "straight", (new, move), y,
                   i[3] if turn else j[2] is None)
        return feed(app(S, head(tag, i[3])), feed(S, maker))

    def entry(i, j):
        if second is None:
            return leaf(i, j)
        return pair(leaf(i, j), leaf(i, j, 1))

    tab = bank(V, tuple(bank(U, tuple(entry(i, j) for i in TAGS)) for j in TAGS))
    zero = pair(head(ZERO), S)
    library = pair(tab, cell(zero))
    empty = pair(head(EMPTY), pair(library, cell(zero)))
    focus = empty
    for pos, x in enumerate(reversed(word)):
        focus = pair(head(("base", START, x, pos == 0)), pair(library, cell(focus)))
    seed = app(cell(focus), cell(empty))
    assert seed.redex and seed.l.normal and seed.r.normal
    pad.cache_clear()
    app.cache_clear()
    return seed


def serialize(seed):
    """S-DAG-1 encodes only application edges. Node 0 denotes S."""
    ids, nodes, work = {S: 0}, [], [seed]
    while work:
        t = work.pop()
        if t in ids:
            continue
        if t.l not in ids or t.r not in ids:
            work.extend((t, t.r, t.l))
            continue
        nodes.append(f"{ids[t.l]} {ids[t.r]}\n")
        ids[t] = len(nodes)
    return (f"S-DAG-1 {ids[seed]} {len(nodes)}\n" + "".join(nodes)).encode("ascii")


def load(data):
    lines = iter(data.splitlines())
    magic, root, count = next(lines).split()
    if magic != b"S-DAG-1":
        raise ValueError("unrecognized S-DAG header")
    nodes, sizes = [S], [1]
    for line in lines:
        a, b = map(int, line.split())
        if not (0 <= a < len(nodes) and 0 <= b < len(nodes)):
            raise ValueError("missing child")
        nodes.append(Term(nodes[a], nodes[b]))
        sizes.append(sizes[a] + sizes[b])
    if len(nodes) != int(count) + 1 or not 0 <= int(root) < len(nodes):
        raise ValueError("bad DAG size")
    return nodes[int(root)], sizes[int(root)], int(count)


# The locator takes a snapshot only. It never consults table entries,
# decoded states, syntax markers or an expected path.
def scan(t, segment):
    port = ("R" + segment) * (N + 1) + "LRRL"
    hits = []
    for _ in range(N):
        row = t.route("L")
        if row is None:
            break
        hit = row.route(port)
        if hit is not None:
            hits.append(hit)
        t = t.route("R")
    assert len(hits) <= 1
    return hits[0] if hits else None


def take(t, choices):
    hits = [i for i in choices if t.route("LRRL" + "R"*i + "LRR") is not None]
    assert len(hits) <= 1
    if hits:
        return hits[0], t.route("R")
    return None, None


TO_V, TO_U, TO_CELL = "RRRRL", "RRRRRRL", "RRRRRRR"


def library(t):
    while t is not None:
        i, payload = take(t, (0, 1))
        if i is None:
            return None
        if i == 0:
            return payload.route("L")
        t = payload.route(TO_V)


def pop(t):
    while t is not None:
        i, payload = take(t, (2, 3, 4))
        if i is None:
            return None
        if i != 4:
            return payload.route("R" if i == 2 else TO_CELL)
        t = payload.route(TO_U)


def successor(t):
    lib = library(t.route("RRRRL"))
    if lib is None:
        return None
    t = lib.route("L")
    for segment in (V, U):
        if t is None:
            return None
        t = scan(t, segment)
    installed = t and t.route("LLRL")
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


def live_tag(strip):
    hits = []
    for i in range(N):
        if strip is None:
            break
        if strip.route("LRR") is not None:
            hits.append(i)
        strip = strip.route("R" + V)
    assert len(hits) <= 1
    return TAGS[hits[0]] if hits else None


def alarm(t):
    return live_tag(t.route("RRRRLLL"))


def stream(root, count):
    """Read the initial control and at most count successive physical writes."""
    out = []
    while root is not None:
        tag = alarm(root)
        if tag is None:
            break
        out.append(tag)
        if len(out) == count + 1:
            break
        root = successor(root)
    return out


def carry_result(root):
    """Emit the changed prefix up to and including the first carry-clear signal.

    No input length or step bound is supplied. Every successor moves strictly
    down in the current finite tree. An absent lamp always means "wait".
    """
    prefix = []
    while root is not None:
        tag = alarm(root)
        if tag is None:
            return None
        if tag[2] is not None:
            prefix.append(tag[2])
        if tag[1][0] == 1:
            return tuple(prefix)
        root = successor(root)
    return None


def peek(desc):
    """Live.peek on a normal descriptor."""
    m = desc.l.r.r.r.r.r
    slot = 0
    while m is not S:
        assert m.l is S
        slot += 1
        m = m.r
    return TAGS[slot]


def stack(desc):
    tag = peek(desc)
    if tag[0] in ("zero", "baseEmpty"):
        return ()
    if tag[0] == "base":
        tail = stack(desc.r.r.r.r)
    elif tag[0] == "straight":
        tail = stack(desc.r.r.r.r.r.l.r)
    else:
        tail = stack(desc.r.r.r.r.r.r.r.l.r)[1:]
    return (tag[2],) + tail


def read_call(t):
    """Independent diagnostic. Decode both stored stacks with Live.stacksAt."""
    left = t.child(False)
    l = left.open()
    if l.color == 34:
        old = left.child(True)
        if l.l.color == 34:
            old = old.child(True)
        ctx = old.open()
    elif l.l.r.l is S:
        focus, opposite = l.r.r, t.child(True).open().r.r
        return peek(opposite)[1], stack(focus), stack(opposite)
    else:
        ctx = t.child(True).open()
    assert ctx.normal
    return peek(ctx.r.r.r)[1], stack(ctx.l.r), stack(ctx.r.r.r)


def inspect_calls(root, count):
    calls = []
    while root is not None:
        calls.append(read_call(root))
        if len(calls) == count + 1:
            break
        root = successor(root)
    return calls


# (new state, write bit, move right). State 0 carries, state 1 copies.
INCREMENT = (((1, 1, 1), (0, 0, 1)), ((1, 0, 1), (1, 1, 1)))


def bits(word):
    return "".join(map(str, word))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="110",
                        help="input bits in least-significant-first order")
    parser.add_argument("--rounds", type=int, default=10000)
    parser.add_argument("--save", type=Path, help="write the plain S-DAG-1 seed")
    args = parser.parse_args()
    if set(args.word) - set("01") or args.rounds < 0:
        parser.error("need binary input and a nonnegative round count")
    word = tuple(map(int, args.word))
    data = serialize(compile_seed(INCREMENT, word))
    if args.save:
        args.save.write_bytes(data)
    seed, leaves, nodes = load(data)
    print(f"{N} tags, {N*N:,} table entries, {nodes:,} DAG applications, {leaves:,} S leaves")
    print("Seed SHA-256", sha256(data).hexdigest())
    print(f"Input {bits(word)!r} (least significant bit first)")
    for outer in (False, True):
        name = "outermost" if outer else "innermost"
        root = Snapshot(seed, args.rounds, outer)
        tags = stream(root, len(word) + 1)
        print(f"Parallel {name}, round {args.rounds}")
        for i, (kind, (state, right), symbol, _) in enumerate(tags):
            print(f"  {i}  {kind:9}  state {state}  move {'R' if right else 'L'}  "
                  f"symbol {'-' if symbol is None else symbol}")
        prefix = carry_result(Snapshot(seed, args.rounds, outer))
        if prefix is not None:
            print("  Carry cleared. Changed prefix", bits(prefix))
        if len(tags) == len(word) + 2:
            print("  Output", bits(tag[2] for tag in tags[1:]))
        else:
            print("  Waiting for the full output. Increase --rounds.")


if __name__ == "__main__":
    main()
