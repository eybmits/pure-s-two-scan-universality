"""A fixed one-tape interpreter, with an explicit compiler from binary TMs.

The interpreter table depends only on the register layout below. Guest machine
instructions and input appear solely as tape data. No third-party dependencies.
"""
from __future__ import annotations

from tape_view import OPS, SYMBOLS, STATES, Q, G, FETCH, HALT, TRAP, layout, stacks


def _rule(q, a):
    """Expand one fixed transition. Results are (next state, written symbol, direction)."""
    if q in ("halt", "trap"):
        return q, a, 1
    if q == "fetch" and a in OPS:
        return "mark" + a, a, 0
    if q.startswith("mark") and a == ".":
        op = q[4:]
        return "seek" + op, "A", int("R" in op)
    if q.startswith("seek"):
        op = q[4:]
        side = "R" if "R" in op else "L"
        if a != "_":
            return q, a, int(side == "R")
        if op.startswith("pop"):
            return "take" + side, "_", int(side == "L")
        return side + "0", op[-1], int(side == "L")
    if q in ("takeL", "takeR"):
        side = q[-1]
        if a in ("0", "1"):
            return side + a, "_", int(side == "L")
        if a == ("$" if side == "L" else "#"):
            return side + "0", a, int(side == "L")
    if q in ("L0", "R0", "L1", "R1"):
        if a == "A":
            return "select" + q[-1], ".", 1
        return q, a, int(q[0] == "L")
    if q in ("select0", "select1") and a in OPS:
        return ("field" if q == "select0" else "skip"), a, 1
    if q == "skip" and a in ("!", "|", "^"):
        return "bars", a, 1
    if q == "bars" and a == "+":
        return q, a, 1
    if q in ("field", "bars"):
        if a == "!":
            return "halt", a, 1
        if a == "^":
            return "next", a, 1
        if a == "|":
            return "origin", "M", 0
    if q == "next":
        return ("fetch" if a == "." else q), a, 1
    if q in ("origin", "rewind", "jump", "finish"):
        if a == "$":
            dest = {"origin": "first", "rewind": "findM",
                    "jump": "cursor", "finish": "enter"}[q]
            return dest, a, 1
        return q, a, 0
    if q == "first" and a == ".":
        return "rewind", "@", 0
    if q == "findM":
        return ("tick" if a == "M" else q), a, 1
    if q == "tick":
        if a == "x":
            return q, a, 1
        if a == "+":
            return "jump", "x", 0
        if a in ("!", "^", "|", ".", "@", "#"):
            return "restore", a, 0
    if q == "cursor":
        return ("advance", ".", 1) if a == "@" else (q, a, 1)
    if q == "advance":
        return ("rewind", "@", 0) if a == "." else (q, a, 1)
    if q == "restore":
        if a == "x":
            return q, "+", 0
        if a == "M":
            return "finish", "|", 0
    if q == "enter":
        return ("fetch", ".", 1) if a == "@" else (q, a, 1)
    return "trap", a, 1


def _transition(q, a):
    state, written, direction = _rule(q, a)
    return Q[state], G[written], direction


# The materialized universal table is fixed before a guest is read.
TABLE = tuple(tuple(_transition(q, a) for a in SYMBOLS) for q in STATES)


def program(machine):
    """Compile a nonempty binary write-and-move TM to stack instructions.

    Each row contains two triples [target,bit,"L"|"R"] or null transitions.
    The target null means halt after writing and moving. A whole null
    transition means halt without changing the tape or head.
    """
    if not isinstance(machine, list) or not machine:
        raise ValueError("the guest must be a nonempty list of state rows")
    code = []
    for q, row in enumerate(machine):
        if not isinstance(row, list) or len(row) != 2:
            raise ValueError(f"state {q} needs a transition for each bit")
        code.append((q, "popR", (q, 0), (q, 1)))
        for b, instruction in enumerate(row):
            label = (q, b)
            if instruction is None:
                code.append((label, "pushR" + str(b), None, None))
                continue
            if not isinstance(instruction, list) or len(instruction) != 3:
                raise ValueError("an instruction must contain [target, write, move]")
            dest, c, move = instruction
            if dest is not None and (type(dest) is not int or not 0 <= dest < len(machine)):
                raise ValueError(f"invalid target {dest}")
            if type(c) is not int or c not in (0, 1) or move not in ("L", "R"):
                raise ValueError("write must be a bit, move must be L or R")
            if move == "R":
                code.append((label, "pushL" + str(c), dest, None))
            else:
                code.append((label, "pushR" + str(c), (q, b, "take"), None))
                code.append(((q, b, "take"), "popL", (q, b, 0), (q, b, 1)))
                for t in (0, 1):
                    code.append(((q, b, t), "pushR" + str(t), dest, None))
    indices = {label: i for i, (label, *_) in enumerate(code)}
    def target(d):
        return None if d is None else indices[d]
    return [(op, target(d0), target(d1)) for _, op, d0, d1 in code]


def encode(code, bits=""):
    """Build the physical interpreter configuration (q, dir, focus, opposite)."""
    if not code or any(b not in "01" for b in bits):
        raise ValueError("empty program or nonbinary tape")
    tokens = []
    for i, (op, d0, d1) in enumerate(code):
        if op not in OPS:
            raise ValueError("bad opcode")
        tokens.extend((".", op))
        for d in (d0, d1):
            if d is None:
                tokens.append("!")
            elif type(d) is not int or not 0 <= d < len(code):
                raise ValueError("jump outside program")
            elif d == i + 1:
                tokens.append("^")
            else:
                tokens.append("|")
                tokens.extend(["+"] * d)
    # The rightmost stack symbol is the guest's current cell.
    right = tokens[1:] + ["#"] + list(reversed(bits))
    return FETCH, 1, tuple(G[s] for s in right), (G["."], G["$"])


def step(config):
    """Reference interpreter step. Used for validation, never by the S evaluator."""
    q, d, f, v = config
    if q in (HALT, TRAP):
        raise ValueError("stopped interpreter")
    qq, c, r = TABLE[q][f[0] if f else 0]
    nf, nv = (f[1:], (c,) + v) if d == r else (v, (c,) + f[1:])
    return qq, r, nf, nv


def execute(config, limit):
    for i in range(limit + 1):
        q = config[0]
        if q == TRAP:
            raise ValueError("malformed interpreter configuration")
        if q == HALT or i == limit:
            return i, config
        config = step(config)
