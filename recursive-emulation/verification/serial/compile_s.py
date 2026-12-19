"""Compile finite write-and-move machines into literal pure S trees.

The result contains only application edges. Node 0 denotes S. Record i, for
i starting at 1, has two child indices less than i. The last node is the root.
The scheduler's capacity is an external parameter, fixed across all guests.
"""
from argparse import ArgumentParser
from array import array
from functools import cache
from pathlib import Path
import json
import sys

STOP, GO, BIT0, BIT1, START, BAD = range(6)
TOKENS = ("stop", "go", "0", "1", "start", "bad")


def compile_s(table, config, blank=0, slots=None, second=None, vertices=False):
    """table[q][a] = (next state, written symbol, direction, emitted token).
    config = (state, direction, focus, opposite). Stacks are nearest first.
    """
    state, direction, focus, opposite = config
    if not table or not table[0]:
        raise ValueError("the state and symbol sets must be nonempty")
    states, symbols = range(len(table)), range(len(table[0]))
    if (state not in states or direction not in (0, 1) or blank not in symbols
            or any(a not in symbols for a in (*focus, *opposite))):
        raise ValueError("invalid initial configuration")
    if vertices and second is None:
        raise ValueError("configuration labels require two tables")
    if second is not None and len(second) != len(table):
        raise ValueError("the two tables must have the same number of states")
    for row in (table if second is None else list(table) + list(second)):
        if len(row) != len(symbols):
            raise ValueError("table is not rectangular")
        for q, a, r, sym in row:
            if q not in states or a not in symbols or r not in (0, 1) or sym not in range(6):
                raise ValueError("invalid instruction")

    # The two coordinate lists are exactly DepthS.focusIndex and oppositeIndex.
    marks = [None] + [(q, d) for q in states for d in (0, 1)]
    fkeys = [(a, last) for a in [None, *symbols] for last in (False, True)]
    okeys = [(control, empty) for control in marks for empty in (False, True)]
    fi = {v: i for i, v in enumerate(fkeys)}
    oi = {v: i for i, v in enumerate(okeys)}
    need = max(len(fi), len(oi))
    n = need if slots is None else slots
    if n < need:
        raise ValueError(f"at least {need} slots are required")

    edges = array("I")
    if edges.itemsize != 4:
        raise RuntimeError("32-bit unsigned integer arrays required")
    s = 0

    def app(a, b):
        edges.append(a)
        edges.append(b)
        return len(edges) // 2

    def pair(a, b):
        return app(app(s, a), b)

    A = app(s, s)
    B = app(s, A)
    builder = pair(pair(A, B), B)

    def cell(x):
        return app(B, app(s, x))

    @cache
    def pad(k, x):
        for _ in range(k):
            x = app(A, x)
        return x

    def feed(g, k):
        return pair(app(s, k), g)

    def loads(k, x):
        for _ in range(k):
            x = feed(A, x)
        return x

    glyphs = [s]
    for _ in range(5):
        glyphs.append(app(s, glyphs[-1]))
    badges = [pair(app(s, app(s, z)), s) for z in glyphs]
    pulse_end = cell(s)

    @cache
    def ports(a, tail_empty, control):
        return pair(pad(n + 71 - fi[a, tail_empty], pulse_end),
                    pad(n + 62 - oi[control, a is None], pulse_end))

    zero = pair(pair(s, ports(None, True, None)), s)
    end = pad(19, cell(zero))

    @cache
    def front(a, tail_empty, control):
        return pair(end, ports(a, tail_empty, control))

    @cache
    def core(a, tail_empty, control, turn, exhausted):
        mode = 24 if turn else 2 if exhausted else 6
        k = feed(s, pad(8 + mode, builder))
        k = feed(app(s, front(a, tail_empty, control)), k)
        k = loads(2, k)
        k = feed(pad(4, A), k)
        k = loads(20, k)
        k = feed(pad(1 if turn else 10, A), k)
        k = loads(n + 30, k)
        k = pad(n + 64, k)
        return pad(61, loads(64, k))

    @cache
    def entry(label, body):
        return pair(badges[label], body)

    @cache
    def notice(bit, turn, header, label, body):
        # DepthNotice.message, including the direction and symbol pulse pair.
        data = pair(A if bit else s, pair(A if turn else s, pair(header, glyphs[label])))
        return pair(pair(app(s, app(s, data)), s), body)

    def command(actions, focus_key, opposite_key, bit):
        a, exhausted = focus_key
        ctrl, empty = opposite_key
        if ctrl is None:
            body = core(None, True, None, False, exhausted)
            if vertices:
                return notice(bit, False, front(None, True, None), BAD, body)
            return entry(BAD, body)
        q, prev = ctrl
        post, write, move, label = actions[q][blank if a is None else a]
        turn = move != prev
        body = core(write, exhausted if turn else empty, (post, move), turn,
                    False if turn else exhausted)
        if vertices:
            header = front(write, exhausted if turn else empty, (post, move))
            return notice(bit, turn, header, label, body)
        return entry(label, body)

    def bank(keys, row):
        t = s
        for key in reversed(keys):
            t = pair(t, pad(1, row(key)))
        return t

    def slot(i, j):
        cmd = command(table, i, j, 0)
        if second is None:
            return cmd
        return pad(n + 127, pair(cmd, command(second, i, j, 1)))

    @cache
    def inner(j):
        return bank(fkeys, lambda i: slot(i, j))

    def booth(j):
        return pad(44, cell(inner(j)))

    outer = bank(okeys, booth)
    library = pad(27, cell(outer))

    def base(stack):
        mark = state, direction
        t = pair(front(None, True, mark), pair(library, pad(7, cell(zero))))
        empty = True
        for a in reversed(stack):
            t = pair(front(a, empty, mark), pair(library, pad(7, cell(t))))
            empty = False
        return t

    u = base(focus)
    left = pad(25, cell(u))
    v = base(opposite)
    root = app(left, cell(v))
    if vertices:
        # Framing has no reduction step of its own. It preserves the phase.
        env = pair(v, pair(v, pair(u, cell(v))))
        saved = pair(s, pair(outer, env))
        initial = pair(s, pair(inner(((state, direction), not opposite)), saved))
        for _ in range(n + 127):
            root = app(s, root)
        pair(initial, root)
    return n, edges


def save(path, edges):
    if sys.byteorder != "little":
        edges = edges[:]
        edges.byteswap()
    with Path(path).open("wb") as stream:
        edges.tofile(stream)


def interpreter(machine, word, report=True):
    """Use one fixed physical table and write the guest and bits on its tape."""
    import universal as u
    return physical_table(report), u.encode(u.program(machine), word)


def physical_table(report=True):
    """Fixed transition and output table, independent of both input words."""
    import universal as u
    tbl = [[(*tr, STOP if q == u.HALT else GO) for tr in row]
           for q, row in enumerate(u.TABLE)]
    if not report:
        return tbl
    # After the interpreter halts, output the guest's left stack, nearest
    # cell first. Walk to $, mark the start at the next cell, then emit the
    # framing 1 at $ and the stored bits in farthest-to-nearest order.
    start, emit = len(tbl), len(tbl) + 1
    tbl[u.HALT] = [(start, a, 1, GO) if c == "$" else (u.HALT, a, 0, GO)
                   for a, c in enumerate(u.SYMBOLS)]
    tbl.append([(emit, a, 0, START) for a in range(len(u.SYMBOLS))])
    tbl.append([(emit, a, 0, {"$": BIT1, "0": BIT0, "1": BIT1}.get(c, STOP))
                for a, c in enumerate(u.SYMBOLS)])
    return tbl


def pack(symbols):
    """Encode physical symbols as the binary program of InterpLoader.lean."""
    from tape_view import G
    return "".join("1"*G[a]+"0" for a in symbols)


def binary_config(p, x):
    """The total binary loader from the closed period-290 theorem."""
    from tape_view import G, FETCH
    if any(b not in "01" for b in p+x):
        raise ValueError("the program and input must be binary")
    focus = []
    i = 0
    for b in p:
        if b == "0":
            focus.append(i)
            i = 0
        else:
            i = (i+1) % 20
    # At the separator, discard any unfinished group. The final eight bits
    # are the same for every program, including the empty program.
    for b in x:
        focus.extend(G[s] for s in ("01" if b == "0" else "011"))
    focus.extend(G[s] for s in "01101111")
    return FETCH, 1, tuple(focus), (G["."], G["$"])


def binary(p, x):
    return physical_table(), binary_config(p, x)


def direct(spec):
    """JSON interface with names for the token and direction fields."""
    table = [[(q, a, ("L", "R").index(d), TOKENS.index(v)) for q, a, d, v in row]
             for row in spec["table"]]
    return table, (spec.get("state", 0), ("L", "R").index(spec.get("direction", "R")),
                   spec["focus"], spec.get("opposite", []))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--machine", type=Path)
    source.add_argument("--guest", type=Path)
    source.add_argument("--program", help="binary program for the fixed 21-state loader")
    parser.add_argument("--input", default="")
    parser.add_argument("--halt-only", action="store_true")
    parser.add_argument("--slots", type=int)
    parser.add_argument("--vertices", action="store_true",
                        help="include the configuration projection for a binary machine")
    parser.add_argument("-o", type=Path, required=True)
    args = parser.parse_args()
    other = None
    if args.program is not None:
        if args.halt_only or args.vertices or args.slots not in (None, 162):
            parser.error("--program requires the 40-state serial machine with 162 slots")
        tab, cfg = binary(args.program, args.input)
    elif args.guest:
        tab, cfg = interpreter(json.loads(args.guest.read_text()), args.input, not args.halt_only)
    else:
        if args.halt_only or args.input:
            parser.error("--input requires --guest or --program and --halt-only requires --guest")
        spec = json.loads(args.machine.read_text())
        tab, cfg = direct(spec)
        if "second" in spec:
            other = direct(dict(spec, table=spec["second"]))[0]
    n, tree = compile_s(tab, cfg, slots=args.slots, second=other, vertices=args.vertices)
    save(args.o, tree)
    print(f"States {len(tab)}, symbols {len(tab[0])}, application records {len(tree)//2:,}.")
    print(f"Run with --slots {n} (period {n+128}).")
