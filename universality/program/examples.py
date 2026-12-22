"""Prints all numbers in the two examples of Section 11, and two examples to compare with."""
from s_universal import *

def leaves(t):
    count = [1]                                    # a term has a larger number than its parts
    for x in range(1, t + 1): count.append(count[left[x]] + count[right[x]])
    return count[t]

def subterms(t):                                   # different subterms besides S
    seen, stack = {S}, [t]
    while stack:
        x = stack.pop()
        if x not in seen: seen.add(x); stack += [left[x], right[x]]
    return len(seen) - 1

def first(visible):                                # the least n with visible(n), which is monotone
    high = 1
    while not visible(high): high *= 2
    low = high // 2
    while high - low > 1:
        n = (low + high) // 2
        low, high = (low, n) if visible(n) else (n, high)
    return high

print("Example 1. The successor of x = 111.")
M, label = successor()
A = M.A("111" + "_")
print("tags N =", len(M.tags), " commands =", len(M.K))
print("leaves =", leaves(A), " different subterms besides S =", subterms(A))
def state(n, steps):                               # the state that is read after the given steps
    node = (A, 0)
    for _ in range(steps): node = node and M.go(node, n)
    found = node and M.seen(node, n)
    return found and found[0][1][0]
row = []
while not row or row[-1][1] != "#":
    since = first(lambda n: state(n, len(row)))
    row.append((len(row), label[state(since, len(row))], since))
print("steps, label, visible for all n >=")
for x in row: print("  %d  %s  %d" % x)
print("D(I^n(A)) for n = %d, %d, %d:" % (since - 1, since, 10 * since),
      *(M.D(A, n, label) for n in (since - 1, since, 10 * since)))
print("D(I^n(A_empty)) for n = %d:" % (10 * since), M.D(M.A("_"), 10 * since, label))

print("The same reader, but instructions that exchange 0 and 1, and again x = 111.")
exchange = {(q, g): ("end", g, "R") for q in label for g in "01_"}
for q in label:
    if q != "end": exchange[q, "0"], exchange[q, "1"] = ("one", "0", "R"), ("zero", "1", "R")
A = Machine(label, "01_", "_", "start", exchange).A("111" + "_")       # M.D is still the old reader
since = first(lambda n: M.D(A, n, label) is not None)
print("D(I^n(A)) for n = %d, %d, %d:" % (since - 1, since, 10 * since),
      *(M.D(A, n, label) for n in (since - 1, since, 10 * since)))

print("Example 2. Write the choice b and move to the right.")
M = Machine(["q"], "01", "0", "q", *[{("q", g): ("q", b, "R") for g in "01"} for b in "01"])
A = M.A("0")                                       # the empty input and one blank
print("tags N =", len(M.tags))
print("leaves =", leaves(A), " different subterms besides S =", subterms(A))
print("length of w, number of vertices, all visible for all n >=")
def vertices(n, depth): return M.V((A, 0), n, depth)
for length in range(1, 7):
    since = first(lambda n: len(vertices(n, length)) == 2 ** (length + 1) - 1)
    print("  %d  %d  %d" % (length, 2 ** length, since))
shown = vertices(since, 7)
tapes = {w: "".join(reversed(M.configuration(t)[2])) for w, (t, k) in shown.items()}
print("vertices of length at most 6 displayed by I^%d(A):" % since, sum(len(w) < 7 for w in shown))
print("each word stands on its own tape:", all(tapes[w] == w for w in tapes))
print("the same for n = %d:" % (since - 1), len(vertices(since - 1, 6)))

print("The machines 0, 1 and 2 of SExamples.wls, to compare with the Wolfram Language package.")
def states(rules, count, word, steps):             # rules in the form of the function TuringMachine
    symbols = sorted({g for _, g in rules})
    M = Machine(range(1, count + 1), symbols, 0, 1,
                {k: (q, g, "R" if d == 1 else "L") for k, (q, g, d) in rules.items()})
    A = M.A(word + [0])
    node, found = (A, 0), []
    while node and len(found) < steps:
        k, since = M.seen(node, 10**6)
        found.append((k[1][0], since))
        node = M.go(node, 10**6)
    print("leaves =", leaves(A), " (state, visible after round):", *found)
states({(1, 0): (2, 0, 1), (2, 0): (2, 0, 1)}, 2, [], 2)
states({(1, 1): (1, 1, 1), (1, 0): (2, 1, 1), (2, 0): (2, 0, 1), (2, 1): (2, 1, 1)}, 2, [1], 3)
states({(1, 2): (1, 1, -1), (1, 1): (1, 2, -1), (1, 0): (2, 1, 1),
        (2, 2): (1, 0, 1), (2, 1): (2, 2, 1), (2, 0): (1, 2, -1)}, 2, [], 20)
