"""Encoder, evolution and reader of the paper "The S combinator is computation universal".
The names follow the paper."""
import sys
from functools import lru_cache
from pathlib import Path
sys.setrecursionlimit(10**6)

# ==== Terms. A term is a number, S is 0, and equal terms have equal numbers.
DIGITS = "0123456789abcdefghijklmnopqrstuvwxy"
STAR = [[DIGITS.index(x) for x in row]
        for row in Path(__file__).with_name("algebra.txt").read_text().split()]
S = 0
left, right, chi, normal, number = [S], [S], [0], [True], {}

def ap(a, *args):                                  # a b1 b2 ... = ((a b1) b2) ...
    for b in args:
        if (a, b) not in number:
            number[a, b] = len(left)
            left.append(a); right.append(b)
            chi.append(STAR[chi[a]][chi[b]])
            redex = a != S and left[a] != S and left[left[a]] == S        # a = S p q
            normal.append(normal[a] and normal[b] and not redex)
        a = number[a, b]
    return a

@lru_cache(None)
def I(t):                                          # one round of parallel innermost reduction
    l, r = left[t], right[t]
    if normal[t]: return t
    if normal[l] and normal[r]:                    # t = S a b r
        a, b = right[left[l]], right[l]
        return ap(ap(a, r), ap(b, r))
    return ap(I(l), I(r))

def at(node, path, n):
    """A node (t, k) is a subterm that is t after round k. Follow the path from there.
    The result is a node, or None if the path is not open after round n."""
    t, k = node
    for d in path:
        while t == S or chi[left[t]] != 34:        # not yet protected
            if normal[t] or k == n: return None
            t, k = I(t), k + 1
        t = left[t] if d == "L" else right[t]
    return t, k

# ==== Section 4
def pair(a, b): return ap(S, a, b)                 # [a, b]
ell = pair(pair(pair(pair(S, S), S), S), S)
c = pair(ell, S)
def C(u): return pair(ap(S, c), ap(S, u))
G = [pair(S, ap(S, c)), C(c)]
def pack(K, H): return pair(c, pair(K, H))         # <K, H>

# ==== Section 5
@lru_cache(None)
def W(w, a):
    for d in reversed(w): a = pair(a, c) if d == "L" else pair(c, a)
    return a
def Z(sigma, bits):
    z = c
    for b in reversed(bits): z = pair(pair(c, G[b]), W(sigma, z))
    return z
def Tab(sigma, K):
    T, N = ell, len(K)
    for i in reversed(range(N)): T = pair(W(("R" + sigma) * (N - i), C(K[i])), T)
    return T

# ==== Section 6. Records: ("0",) ("nil",m) ("cons",m,g,t) ("straight",m,g,u,v) ("turn",m,g,u,v)
def lst(u):
    if u[0] in ("0", "nil"): return []
    if u[0] == "cons": return [u[2]] + lst(u[3])
    return [u[2]] + (lst(u[4]) if u[0] == "straight" else lst(u[3])[1:])
def e(u): return int(lst(u)[1:] == [])
def tag(u): return u[0], u[1] if len(u) > 1 else None, u[2] if len(u) > 2 else None, e(u)

beta, phi = "LLL", "RRRRLLRL"
def feed(a, b): return pair(ap(S, b), a)
make = pair(pair(ap(S, S), ap(S, ap(S, c))), ap(S, ap(S, c)))
def put(J): return feed(ap(S, J), feed(S, make))

class Machine:
    """deltas: one table (deterministic) or two tables (choices 0 and 1). A table maps
    (state, symbol) to (new state, symbol to write, "L" or "R")."""
    def __init__(self, states, symbols, blank, start, *deltas):
        self.m0, self.choices = (start, "R"), len(deltas)
        self.tags = tags = [(kind, m, g, z) for kind in ("0", "nil", "cons", "straight", "turn")
                            for m in [None] + [(q, d) for q in states for d in "LR"]
                            for g in [None] + list(symbols) for z in (0, 1)]
        N, nr = len(tags), {k: i for i, k in enumerate(tags)}
        n = [S]
        for k in range(N): n.append(ap(S, n[k]))

        @lru_cache(None)
        def J(k, z):                               # the header, for a tag k and a bit z
            one, kind = [int(i == k) for i in tags], k[0]
            old, straight, turn = kind in ("nil", "cons"), kind == "straight", kind == "turn"
            lit = [old, not old, old, straight, turn, turn, not turn and z == 1, not turn and z == 0]
            return pair(Z(beta, one), pair(Z(phi, one), pair(Z("", lit), ap(S, n[nr[k]]))))
        def next_tag(delta, i, j):
            if j[1] is None: return tag(("0",))
            q, d = j[1]
            q1, g1, d1 = delta[q, blank if i[2] is None else i[2]]
            if d1 == d: return "straight", (q1, d1), g1, int(j[2] is None)
            return "turn", (q1, d1), g1, i[3]
        def command(i, j):
            arms = [put(J(next_tag(delta, i, j), i[3])) for delta in deltas]
            return arms[0] if len(arms) == 1 else pair(*arms)
        self.J = J
        self.K = {(i, j): command(i, j) for i in tags for j in tags}
        self.B = {j: Tab(phi, [self.K[i, j] for i in tags]) for j in tags}
        self.T = Tab(beta, [self.B[j] for j in tags])
        self.zero = pair(J(tag(("0",)), 0), S)
        self.Lib = pair(self.T, C(self.zero))

        # The program of the reader (Table 4). For each mode: lamps, path, next mode.
        lamp = lambda i: "LRRL" + "R" * i + "LRR"
        port = lambda sigma, i: "R" * i + "L" + ("R" + sigma) * (N + 1) + "LRRL"
        self.theta = ["RRRRL" + "LL" + ("R" + beta) * j + "LRR" for j in range(N)]
        self.modes = {
            "call":    [([], "RRRRL", "library")],
            "library": [([lamp(0)], "RLL", "outer"),
                        ([lamp(1)], "RRRRRL", "library")],
            "outer":   [([], port(beta, j), "inner") for j in range(N)],
            "inner":   [([], port(phi, i), "write") for i in range(N)],
            "write":   [([], arm + "LLRL", "next") for arm in ([""], ["L", "R"])[self.choices - 1]],
            "next":    [([lamp(5)], "RRRRRRRR", "call"),
                        ([lamp(6)], "RRRRRL", "blank"),
                        ([lamp(7)], "RRRRRRRL", "tail")],
            "blank":   [([lamp(0)], "RLR", "call"),
                        ([lamp(1)], "RRRRRL", "blank")],
            "tail":    [([lamp(2)], "RR", "call"),
                        ([lamp(3)], "RRRRRRRR", "call"),
                        ([lamp(4)], "RRRRRRRL", "tail")]}

    def enc(self, u):                              # the encoding of a record
        if u[0] == "0": return self.zero
        if u[0] in ("nil", "cons"):
            t = self.enc(u[3]) if u[0] == "cons" else self.zero
            return pair(self.J(tag(u), 0), pair(self.Lib, C(t)))
        i, j, x, y = tag(u[3]), tag(u[4]), self.enc(u[3]), self.enc(u[4])
        H = pair(y, pair(y, pair(x, C(y))))
        return pair(self.J(tag(u), e(u[3])), pack(self.K[i, j], pack(self.B[j], H)))
    def A(self, word):                             # the term for an input word
        u = v = ("nil", self.m0)
        for g in reversed(word): u = ("cons", self.m0, g, u)
        return ap(C(self.enc(u)), C(self.enc(v)))

    # ==== The reader. It is applied to the term that n rounds make from a given one.
    def seen(self, node, n):                       # the tag visible at a call, and since which round
        for j, path in enumerate(self.theta):
            found = at(node, path, n)
            if found: return self.tags[j], found[1]
    def go(self, node, n, choice=0):               # from one call to the next
        mode = "call"
        while True:
            routes = self.modes[mode]
            if mode == "write": routes = routes[choice:choice + 1]
            for lamps, path, following in routes:
                if all(at(node, lamp, n) for lamp in lamps) and (end := at(node, path, n)): break
            else: return None
            node, mode = end, following
            if mode == "call": return node
    def D(self, t, n, label):                      # label maps states to ".", "0", "1" or "#"
        node, out = (t, 0), ""
        while node and (found := self.seen(node, n)) and found[0][1]:
            x = label[found[0][1][0]]
            if x == "#": return out
            out += x.strip(".")
            node = self.go(node, n)
        return None
    def V(self, node, n, depth):                   # the vertices of length at most depth
        found = {"": node}
        for b in range(self.choices) if depth else ():
            child = self.go(node, n, b)
            if child: found.update((str(b) + w, x) for w, x in self.V(child, n, depth - 1).items())
        return found

    def configuration(self, t):                    # Lemma 19: mark of v, list of u, list of v
        l, r = left[t], right[t]
        if chi[l] == 34:                           # l = c h or l = l' (S h) with h = [u, s]
            h = right[l] if left[l] == c else right[right[l]]
            u, s = right[left[h]], right[h]
        elif left[l] == ap(S, ap(S, c)): u, s = right[right[l]], r        # C(u) s
        else: u, s = right[left[r]], right[r]                             # [c, s] [u, s]
        v = right[right[s]]
        return self.decode(v)[0][1], self.decode(u)[1], self.decode(v)[1]
    def decode(self, u):                           # tag and list of a record, from its encoding
        J, P = right[left[u]], right[u]
        n, k = right[right[right[right[J]]]], 0
        while n != S: n, k = right[n], k + 1
        k = self.tags[k]
        if k[0] in ("0", "nil"): return k, []
        if k[0] == "cons": return k, [k[2]] + self.decode(right[right[right[P]]])[1]
        H = right[right[right[right[P]]]]
        if k[0] == "straight": return k, [k[2]] + self.decode(right[left[H]])[1]
        return k, [k[2]] + self.decode(right[left[right[right[H]]]])[1][1:]

def successor():                                   # Example 1 of Section 11: f(x) = x + 1
    label = {"start": ".", "carry": "0", "zero": "0", "one": "1", "end": "#"}
    delta = {(q, g): ("end", g, "R") for q in label for g in "01_"}
    for q in ("start", "carry"): delta[q, "1"], delta[q, "0"] = ("carry", "1", "R"), ("one", "0", "R")
    for q in ("zero", "one"): delta[q, "0"], delta[q, "1"] = ("zero", "0", "R"), ("one", "1", "R")
    delta["start", "_"], delta["carry", "_"] = ("start", "_", "R"), ("one", "_", "R")
    return Machine(label, "01_", "_", "start", delta), label

if __name__ == "__main__":
    M, label = successor()
    A = M.A("111" + "_")                           # x = 111, and one more blank
    node, step, x = (A, 0), 0, ""
    while x != "#":
        k, since = M.seen(node, 10**6)
        x = label[k[1][0]]
        print("step", step, "label", x, "visible from round", since)
        node, step = M.go(node, 10**6), step + 1
    for n in since - 1, since, 10 * since: print("D =", M.D(A, n, label), "after", n, "rounds")
    print("D =", M.D(M.A("_"), 10 * since, label), "after", 10 * since, "rounds for the empty word")
