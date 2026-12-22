"""The tests of Section 11. Every test compares the terms with a direct simulation."""
import random, sys
import s_universal as s
from s_universal import S, left, right, chi, normal, ap, pair, C, Tab, Z, Machine, successor, I

# ==== Any kind of reduction, not only parallel innermost. A term is reduced where the reader
# looks. The two children of a protected application are reduced independently of each other.
def contract(t): return ap(ap(right[left[left[t]]], right[t]), ap(right[left[t]], right[t]))
def is_redex(t): return left[t] != S and left[left[t]] != S and left[left[left[t]]] == S

def outermost(t):
    if normal[t]: return t
    return contract(t) if is_redex(t) else ap(outermost(left[t]), outermost(right[t]))
def some_round(t, rng):                            # contract a random maximal set of disjoint redexes
    if normal[t]: return t
    inner = not (normal[left[t]] and normal[right[t]])
    if is_redex(t) and not (inner and rng.random() < 0.5): return contract(t)
    return ap(some_round(left[t], rng), some_round(right[t], rng))
def some_step(t, rng):                             # contract one random redex
    if normal[t]: return t
    if is_redex(t) and (rng.random() < 0.5 or normal[left[t]] and normal[right[t]]): return contract(t)
    l, r = left[t], right[t]
    if normal[r] or not normal[l] and rng.random() < 0.5: return ap(some_step(l, rng), r)
    return ap(l, some_step(r, rng))
def redexes(t):
    return 0 if normal[t] else is_redex(t) + redexes(left[t]) + redexes(right[t])
def yardstick(t):                                  # the map F of Section 3 on an unprotected term
    return t if redexes(t) != 1 else some_step(t, random)

KINDS = {
    "parallel innermost": lambda t, rng: I(t),
    "parallel outermost": lambda t, rng: outermost(t),
    "random rounds": some_round,
    "random rounds and further contractions":
        lambda t, rng: some_round(some_step(t, rng) if rng.random() < 0.5 else t, rng),
    "the map F": lambda t, rng: yardstick(t)}

class Evolution:
    """The terms after 0, 1, 2, ... rounds, only at the places that are asked for."""
    def __init__(self, t, kind, seed): self.terms, self.kind, self.seed = {"": (0, [t])}, kind, seed
    def child(self, place, d, n):
        """If the subterm at the place is protected after round n, add its child in direction d."""
        born, terms = self.terms[place]
        if place + d in self.terms: return self.terms[place + d][0] <= n
        while True:
            t, k = terms[-1], born + len(terms) - 1
            if t != S and chi[left[t]] == 34:
                self.terms[place + d] = k, [left[t] if d == "L" else right[t]]
                return k <= n
            if normal[t] or k >= n: return False
            terms.append(self.kind(t, random.Random("%s %s %d" % (self.seed, place, k))))
    def open(self, place, path, n):
        for d in path:
            if not self.child(place, d, n): return None
            place += d
        return place

def walk(M, evolution, place, n, choice=0):
    """From one call to the next. Also checks that exactly one route is open in every mode."""
    mode, exclusive = "call", True
    while True:
        routes = M.modes[mode]
        if mode == "write": routes = routes[choice:choice + 1]
        ends = [(evolution.open(place, path, n), following) for lamps, path, following in routes
                if all(evolution.open(place, lamp, n) is not None for lamp in lamps)]
        ends = [x for x in ends if x[0] is not None]
        if not ends: return None, exclusive
        exclusive &= len(ends) == 1
        place, mode = ends[0]
        if mode == "call": return place, exclusive

# ==== Direct simulation. A configuration is a state, a head position and a tape.
def configuration(state, word): return state, 0, dict(enumerate(word))
def step(delta, blank, y):
    q, i, tape = y
    q1, g1, d1 = delta[q, tape.get(i, blank)]
    return q1, i + (1 if d1 == "R" else -1), {**tape, i: g1}
def same(M, t, y, blank):                          # compare the label of a vertex with y
    (q, d), front, back = M.configuration(t)
    sign, (state, i, tape) = (1 if d == "R" else -1), y
    read = {i + sign * k: g for k, g in enumerate(front)}
    read.update({i - sign * (k + 1): g for k, g in enumerate(back)})
    return q == state and all(read.get(j, blank) == tape.get(j, blank) for j in {*read, *tape})
def some_table(rng, states):
    return {(q, g): (rng.choice(states), rng.choice("01"), rng.choice("LR")) for q in states for g in "01"}
def some_word(rng): return "".join(rng.choice("01") for _ in range(rng.randint(0, 4)))

# ==== Terms that display a given part (Lemma 20)
def unfold(t, paths):
    """Contract only what is needed to open the paths."""
    paths = {p for p in paths if p}
    if not paths: return t
    while chi[left[t]] != 34:
        assert redexes(t) == 1
        t = I(t)
    return ap(unfold(left[t], {p[1:] for p in paths if p[0] == "L"}),
              unfold(right[t], {p[1:] for p in paths if p[0] == "R"}))
def places(M, t, words):
    """The paths and lamps that the reader uses on its way to the vertices w."""
    evolution, used, place = Evolution(t, KINDS["parallel innermost"], 0), set(), {"": ""}
    for w in sorted(words, key=len)[1:]:
        p, mode = place[w[:-1]], "call"
        while True:
            routes = M.modes[mode]
            if mode == "write": routes = routes[int(w[-1]):int(w[-1]) + 1]
            for lamps, path, following in routes:
                if all(evolution.open(p, x, 10**5) is not None for x in lamps + [path]): break
            used |= {p + x for x in lamps + [path]}
            p, mode = p + path, following
            if mode == "call": break
        place[w] = p
    return used
def some_part(rng, depth, size):
    part = {""}
    while len(part) < size:
        w = rng.choice(sorted(part)) + rng.choice("01")
        if len(w) <= depth: part.add(w)
    return part

# ==== The tests
def fresh():                                       # forget the terms of the previous machine
    s.number.clear(); I.cache_clear(); s.W.cache_clear()
    for x in (left, right, chi, normal): del x[1:]
    s.ell = pair(pair(pair(pair(S, S), S), S), S)
    s.c = pair(s.ell, S)
    s.G = [pair(S, ap(S, s.c)), C(s.c)]
    s.make = pair(pair(ap(S, S), ap(S, ap(S, s.c))), ap(S, ap(S, s.c)))

def test_algebra():
    T, R = s.STAR, range(35)
    assert all(T[T[T[0][a]][b]][x] == T[T[a][x]][T[b][x]] for a in R for b in R for x in R)
    assert all(T[34][x] == T[23][x] == 34 != T[0][x] and T[T[0][x]][y] != 34 for x in R for y in R)
    assert [T[T[0][x]][0] for x in (0, 6, 26, 25)] == [6, 26, 25, 23]
    print("Lemma 6: all 42 875 instances of the identity and the other statements hold.")

def test_successor():
    fresh()
    M, label = successor()
    words = [format(x, "0%db" % m) for m in range(1, 5) for x in range(2 ** m)]
    for x in words:
        value = 1 + int(x[::-1], 2)
        result = format(value, "0%db" % len(x))[::-1]
        assert M.D(M.A(x + "_"), 10**6, label) == result, x
    print("Example 1: D finds the successor of all", len(words), "words of length 1 to 4.")

def test_deterministic(machines=24, inputs=3, steps=14):
    for m in range(machines):
        fresh()
        rng = random.Random(m)
        states = ["p", "q"][:rng.randint(1, 2)]
        delta = some_table(rng, states)
        M = Machine(states, "01", "0", states[0], delta)
        for _ in range(inputs):
            word = some_word(rng)
            t = M.A(word + "0")
            evolution, place, y, far = Evolution(t, KINDS["parallel innermost"], 0), "", configuration(states[0], word), 10**5
            for _ in range(steps):
                place, exclusive = walk(M, evolution, place, far)
                y = step(delta, "0", y)
                assert exclusive and same(M, evolution.terms[place][1][0], y, "0")
    print("%d machines with %d inputs each: state and tape are right after each of %d steps,\n"
          "  and in every mode exactly one route opens." % (machines, inputs, steps))

def test_orders(machines=6, steps=4):
    for m in range(100, 100 + machines):
        fresh()
        rng = random.Random(m)
        states = ["p", "q"][:rng.randint(1, 2)]
        delta = some_table(rng, states)
        M, word = Machine(states, "01", "0", states[0], delta), some_word(rng)
        t, times = M.A(word + "0"), {}
        for name, kind in KINDS.items():
            evolution, y, place = Evolution(t, kind, m), configuration(states[0], word), ""
            for i in range(steps):
                low, high = -1, 1                  # the first round after which the next call is visible
                while walk(M, evolution, place, high)[0] is None: low, high = high, 2 * high
                while high - low > 1:
                    n = (low + high) // 2
                    low, high = (low, n) if walk(M, evolution, place, n)[0] is not None else (n, high)
                place, exclusive = walk(M, evolution, place, high)
                y = step(delta, "0", y)
                assert exclusive and same(M, evolution.terms[place][1][0], y, "0")
                times[name, i] = high
        assert all(times[name, i] <= times["the map F", i] for name in KINDS for i in range(steps))
    print("%d machines, %d steps, %d kinds of reduction: all right, and never later than under F."
          % (machines, steps, len(KINDS)))

def test_nondeterministic(machines=9, depth=4, parts=4):
    for m in range(200, 200 + machines):
        fresh()
        rng = random.Random(m)
        states = ["p", "q"][:rng.randint(1, 2)]
        deltas, word = [some_table(rng, states) for _ in range(2)], some_word(rng)
        M = Machine(states, "01", "0", states[0], *deltas)
        t, y = M.A(word + "0"), {"": configuration(states[0], word)}
        for w in sorted((format(x, "0%db" % k) for k in range(1, depth + 2) for x in range(2 ** k)), key=len):
            y[w] = step(deltas[int(w[-1])], "0", y[w[:-1]])
        shown = M.V((t, 0), 10**5, depth)
        assert len(shown) == 2 ** (depth + 1) - 1
        assert all(same(M, x, y[w], "0") for w, (x, k) in shown.items())
        for _ in range(parts):
            part = some_part(rng, depth, rng.randint(2, 9))
            shown = M.V((unfold(t, places(M, t, part)), 0), 0, depth + 1)
            assert set(shown) == part and all(same(M, x, y[w], "0") for w, (x, k) in shown.items())
    print("%d machines with two instructions: all vertices of length at most %d have the right labels.\n"
          "  For %d random parts a term was reached that displays exactly this part."
          % (machines, depth, machines * parts))

def test_table(largest=4, runs=25):
    """Lemma 14 for small tables, with every contraction of the whole term chosen at random."""
    fresh()
    count = 0
    for N in range(1, largest + 1):
        for k in range(N):
            K = [pair(s.ell, right_comb(i)) for i in range(N)]
            H = Z("", [int(i == k) for i in range(N)])           # shows k along the empty path
            start = ap(Tab("", K), H)
            port = lambda i: "R" * i + "L" + "R" * (N + 1) + "LRRL"
            for seed in range(runs):
                rng, t = random.Random(seed), start
                for _ in range(40):
                    t = some_round(some_step(t, rng) if rng.random() < 0.5 else t, rng)
                    is_open = [follow(t, port(i)) for i in range(N)]
                    assert all(x is None for i, x in enumerate(is_open) if i != k)
                assert is_open[k] is not None
                count += 1
    print("Lemma 14: %d random reductions of whole terms with at most %d rows. Only the port of the\n"
          "  key opens." % (count, largest))
def right_comb(i): return S if i == 0 else ap(S, right_comb(i - 1))
def follow(t, path):
    for d in path:
        if t == S or chi[left[t]] != 34: return None
        t = left[t] if d == "L" else right[t]
    return t

if __name__ == "__main__":                         # python3 tests.py [names], by default all tests
    tests = {"algebra": test_algebra, "table": test_table, "successor": test_successor,
             "deterministic": test_deterministic, "orders": test_orders,
             "nondeterministic": test_nondeterministic}
    for name in sys.argv[1:] or tests: tests[name]()
