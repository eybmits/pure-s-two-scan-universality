"""Fixed field names and output formatting. No transitions."""
# The first entry in the alphabet is the physical blank. Stack data 0 and 1
# are both different from the physical blank.
OPS = ("popL", "popR", "pushL0", "pushL1", "pushR0", "pushR1")
SYMBOLS = ("_", "0", "1", "$", "#", ".", "A", "|", "!", "^", "+", "M", "x", "@") + OPS
STATES = ("fetch", "halt", "trap", "field", "skip", "bars", "next", "origin",
          "first", "rewind", "findM", "tick", "jump", "cursor", "advance",
          "restore", "finish", "enter", "select0", "select1", "takeL", "takeR",
          "L0", "L1", "R0", "R1") + tuple(p + op for p in ("mark", "seek") for op in OPS)
Q = {s: i for i, s in enumerate(STATES)}
G = {s: i for i, s in enumerate(SYMBOLS)}
FETCH, HALT, TRAP = Q["fetch"], Q["halt"], Q["trap"]


def layout(config):
    """View the entire nonblank region in physical left-to-right order."""
    _, direction, f, v = config
    cells = v[::-1] + f if direction else f[::-1] + v
    return tuple(SYMBOLS[x] for x in cells if x != 0)


def stacks(config):
    """At a settled instruction boundary, return nearest-first bit strings."""
    tape = layout(config)
    return "".join(tape[:tape.index("$")]), "".join(tape[tape.index("#")+1:][::-1])
