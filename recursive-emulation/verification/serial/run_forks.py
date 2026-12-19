"""Replay a binary-choice S tree. No source machine or transition table is read."""
from argparse import ArgumentParser
from pathlib import Path
import json
import struct

RIGHT = {0, 2, 6, 8, 10, 12, 13, 14, 16, 17, 19, 21, 22, 23, 24, 26, 27,
         28, 30, *range(32, 51), 53, 62, 63}


class Tree:
    def __init__(self, path, slots):
        self.nodes = [(0, 0)]
        self.live = [False]
        self.slots = slots
        self.period = slots + 128
        if slots < 1:
            raise ValueError("the capacity must be positive")
        for l, r in struct.iter_unpack("<II", Path(path).read_bytes()):
            if max(l, r) >= len(self.nodes):
                raise ValueError("non-backward reference")
            self.app(l, r)
        self.root = len(self.nodes)-1
        self.steps = 0

    def left(self, i):
        return self.nodes[i][0]

    def rest(self, i):
        return self.nodes[i][1]

    def first(self, i):
        return self.rest(self.left(i))

    def app(self, l, r):
        saturated = self.left(l) != 0 and self.left(self.left(l)) == 0
        self.live.append(self.live[l] or self.live[r] or saturated)
        self.nodes.append((l, r))
        return len(self.nodes)-1

    def deep(self, i):
        l, r = self.nodes[i]
        return self.live[l] or self.live[r]

    def directions(self, i, depth, line):
        l, r = self.nodes[i]
        if not self.live[l]:
            return (1,) if self.live[r] else ()
        if not self.live[r]:
            return (0,)
        phase = depth % self.period
        if phase != 1:
            return (int(phase in RIGHT),)
        if line and self.deep(l) != self.deep(r):
            return (int(self.deep(r)),)
        return (0, 1)

    def perform(self, word, line=True, limit=200000, restart=False):
        """Keep choosing the arm of word until the next marked step.
        Restart mode independently descends from the whole root at each step.
        Both modes leave every unselected occurrence unchanged.
        """
        if not word or set(word)-set("01"):
            raise ValueError("use a nonempty binary word")
        start = self.steps
        i = self.root
        trace = []
        prefix = ""

        def rebuild(node):
            for sibling, direction, _ in reversed(trace):
                node = self.app(sibling, node) if direction else self.app(node, sibling)
            return node

        while self.steps-start < limit:
            if not self.live[i]:
                if not trace:
                    raise ValueError("normal form reached")
                other, way, fork = trace.pop()
                if fork:
                    prefix = prefix[:-1]
                i = self.app(other, i) if way else self.app(i, other)
                continue
            l, r = self.nodes[i]
            options = self.directions(i, len(trace), line)
            if options:
                fork = (len(trace) % self.period == 1 and self.live[l] and self.live[r])
                if fork:
                    if len(prefix) >= len(word):
                        raise ValueError("history already filled")
                    way = int(word[len(prefix)])
                    if way not in options:
                        raise ValueError("crossing a committed fork is forbidden")
                    prefix += str(way)
                else:
                    way = options[0]
                trace.append((l if way else r, way, fork))
                i = r if way else l
                continue
            a, b = self.first(l), self.rest(l)
            i = self.app(self.app(a, r), self.app(b, r))
            self.steps += 1
            if self.glyph(a) is not None:
                if prefix != word:
                    raise ValueError("the requested parent is missing")
                self.root = rebuild(i)
                return
            if restart:
                i = rebuild(i)
                trace.clear()
                prefix = ""
        raise RuntimeError("contraction limit exceeded")

    # Everything below is readout. A prefix is accumulated only at
    # phase-one nodes with two non-normal children.
    def badge(self, i):
        if not i or self.live[i] or self.rest(i) or not self.left(i) or self.left(self.left(i)):
            return None
        v = self.first(i)
        for _ in range(2):
            if not v or self.left(v):
                return None
            v = self.rest(v)
        return v

    def glyph(self, i):
        v = self.badge(i)
        if v is None:
            return None
        if self.left(v):  # extended label used by the configuration projection
            v = self.skip(v, 3)
        k = 0
        while v:
            if self.left(v) or k == 5:
                return None
            v = self.rest(v)
            k += 1
        return "TG01SB"[k]

    def skip(self, i, count):
        for _ in range(count):
            i = self.rest(i)
        return i

    def width(self, i):
        n = 0
        while self.left(i) and self.nodes[self.left(i)] == (0, 0):
            i = self.rest(i)
            n += 1
        return n

    def stacks(self, k):
        h = self.skip(k, 4)
        return self.first(self.skip(h, 2)), self.first(h)

    def ports(self, i):
        p = self.rest(self.first(i))
        return self.first(p), self.rest(p)

    def read_stack(self, i):
        out = []
        drop = False
        while i:
            symbol = (self.slots+71-self.width(self.ports(i)[0]))//2 - 1
            if symbol < 0:
                break
            if not drop:
                out.append(symbol)
            r = self.rest(i)
            if self.first(r):
                i, drop = self.skip(self.rest(r), 9), False
            else:
                f = self.skip(self.first(self.skip(r, 2)), 20)
                k = self.skip(self.first(f), self.slots+94)
                u, v = self.stacks(k)
                drop = self.first(self.rest(f)) == 0
                i = u if drop else v
        return out

    def extract(self, k):
        u, v = self.stacks(k)
        mark = (self.slots+62-self.width(self.ports(v)[1]))//2-1
        return (mark//2, mark%2, self.read_stack(u), self.read_stack(v))

    def current(self):
        """One snapshot, no prior states, history, source program or input.
        For --vertices line seeds, return the last bit and current tape.
        The initial field is used only if there are no receipts.
        """
        work = [self.root]
        while work:
            i = work.pop()
            if not self.live[i]:
                continue
            l, r = self.nodes[i]
            w = self.badge(l)
            if w is None:
                # Right-first traversal finds the last committed receipt.
                work.extend((l, r))
                continue
            if not self.left(w):
                raise ValueError("the seed needs configuration labels")
            bit = int(bool(self.first(w)))
            turn = bool(self.first(self.rest(w)))
            port_f, port_v = self.ports(self.skip(w, 2))
            symbol = (self.slots + 71 - self.width(port_f)) // 2 - 1
            mark = (self.slots + 62 - self.width(port_v)) // 2 - 1
            u, v = self.stacks(r)
            left, right = self.read_stack(u)[1:], self.read_stack(v)
            focus, tail = (right, left) if turn else (left, right)
            return bit, (mark // 2, mark % 2, focus, [symbol] + tail)
        k = self.first(self.root)
        if not k:
            raise ValueError("missing initial configuration field")
        return None, self.extract(k)

    @staticmethod
    def vertex(state):
        q, direction, focus, opposite = state
        head = focus[0] if focus else 0
        left, right = (opposite, focus[1:]) if direction else (focus[1:], opposite)
        def strip(xs):
            end = len(xs)
            while end and xs[end-1] == 0:
                end -= 1
            return xs[:end]
        return q, strip(left), head, strip(right)

    def scan(self):
        found = {}
        stack = [(self.root, 0, "")]
        while stack:
            i, depth, w = stack.pop()
            if not self.live[i]:
                continue
            l, r = self.nodes[i]
            tok = self.glyph(l)
            if tok is not None:
                if w in found:
                    raise RuntimeError("two visible receipts have the same address")
                found[w] = (tok, self.extract(r))
            fork = depth % self.period == 1 and self.live[l] and self.live[r]
            stack.append((r, depth+1, w+"1" if fork else w))
            stack.append((l, depth+1, w+"0" if fork else w))
        return found


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("seed", type=Path)
    args.add_argument("--slots", type=int, required=True)
    order = args.add_mutually_exclusive_group(required=True)
    order.add_argument("--line", help="one path, e.g. 010")
    order.add_argument("--cut", nargs="+", help="edge insertions, e.g. 0 1 11 01")
    args.add_argument("--vertices", action="store_true", help="read the current two-sided tape on a line")
    spec = args.parse_args()
    if spec.vertices and spec.line is None:
        args.error("--vertices requires --line")
    t = Tree(spec.seed, spec.slots)
    if spec.vertices:
        print(json.dumps(dict(steps=0, vertex=t.vertex(t.current()[1]))))
    sequence = spec.cut or [spec.line[:i+1] for i in range(len(spec.line))]
    old = t.scan()
    for w in sequence:
        t.perform(w, line=spec.line is not None)
        current = t.scan()
        if set(current) != set(old) | {w} or any(old[v] != current[v] for v in old):
            raise RuntimeError("unexpected change in observations")
        old = current
        info = dict(steps=t.steps, history=w, token=current[w][0],
                    pre_action_tape=current[w][1], visible=list(current))
        if spec.vertices:
            bit, state = t.current()
            if bit != int(w[-1]):
                raise RuntimeError("choice in receipt disagrees with branch")
            info["vertex"] = t.vertex(state)
        print(json.dumps(info))
