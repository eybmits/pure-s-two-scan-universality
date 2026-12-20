#!/usr/bin/env python3
"""Replay the Lean-exported ClosedLO.program on two binary stacks.

Run python3 run_lo.py with the bundled CSVs, or regenerate them first with
lake env lean verification/closed/ExportLO.lean from the project root and
compare both files with the bundled versions. The instruction counts measure
the two-stack computation in SpineUniversal.simulation. This script does
not construct S trees or count leftmost-outermost contractions.
"""

import argparse
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAMPLES = ["", "0", "1", "01", "10"]
OPS = {"popL", "popR", "pushL0", "pushL1", "pushR0", "pushR1"}


def rows(name, columns):
    with (HERE / name).open(encoding="ascii", newline="") as stream:
        reader = csv.reader(stream)
        if next(reader, None) != columns.split(","):
            raise ValueError(f"{name} has an unexpected header")
        yield from reader


def read_table():
    table = []
    for pc, op, zero, one in rows("program.csv", "pc,op,zero,one"):
        if int(pc) != len(table) or op not in OPS:
            raise ValueError(f"Invalid instruction at row {len(table)}")
        targets = tuple(int(t) if t else None for t in (zero, one))
        table.append(("R" in op, op[-1] if op.startswith("push") else None, targets))
    if len(table) != 23081:
        raise ValueError("Expected 23081 instructions")
    for pc, (_, _, targets) in enumerate(table):
        if any(t is not None and not 0 <= t < len(table) for t in targets):
            raise ValueError(f"Invalid target at pc {pc}")
    return table


def encode(program, data):
    """Independently implement ClosedLO.bits using indices in InterpTable.symbols."""
    # Explicit.unpack uses a counter modulo 20 and emits on each zero.
    letters = [5]  # dot
    letters.extend(len(run) % 20 for run in program.split("0")[:-1])
    for bit in data:
        letters.extend([1, 2, 2] if bit == "1" else [1, 2])
    letters.extend([1, 2, 2, 1, 2, 2, 2, 2])  # Post.endWord
    # plusNone shifts indices by one. Macro.letter adds another leading one.
    return "".join("0" + "1" * (index + 2) for index in letters)


def run(table, bits, limit=1_000_000):
    # Lean loads bits.reverse with the head on top. Python uses the list end.
    stacks = ([], list(bits))
    pc = 0
    for steps in range(1, limit + 1):
        right, push, targets = table[pc]
        stack = stacks[right]
        if push is None:
            result = stack.pop() if stack else "0"
        else:
            stack.append(push)
            result = "0"
        pc = targets[result == "1"]
        if pc is None:
            # OpResult gives the left stack top first. The reader reverses it.
            return "".join(stacks[0]), steps
    raise RuntimeError(f"No halt within {limit} stack instructions. This does not imply divergence.")


def main():
    parser = argparse.ArgumentParser(description="Run the fixed two-stack table from Theorem 40.")
    parser.add_argument("--input", help="binary input for one run, including the empty word")
    parser.add_argument("--program", help="binary program in the 21-state loader format (default: complement)")
    parser.add_argument("--limit", type=int, default=1_000_000, help="instruction limit per run")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    table = read_table()
    cases = list(rows("samples.csv", "program,input,bits,expected"))
    if [x for _, x, _, _ in cases] != SAMPLES:
        raise ValueError("Expected all five sample inputs in order")
    program = cases[0][0]
    if len(program) != 309 or set(program) - set("01"):
        raise ValueError("Expected a 309-bit complement program")
    if args.input is not None or args.program is not None:
        p = program if args.program is None else args.program
        x = args.input or ""
        if set(p + x) - set("01"):
            parser.error("Both the program and the input must be binary words")
        bits = encode(p, x)
        try:
            actual, steps = run(table, bits, args.limit)
        except RuntimeError as err:
            parser.exit(1, f"{err}\n")
        print(f"Input {x!r}  Output {actual!r}  Stack instructions {steps}")
        return
    print(f"ClosedLO.program has {len(table)} instructions")
    print(f"Complement.binary has {len(program)} bits")
    print("input,seed_bits,stack_instructions,expected,observed")
    for p, x, bits, expected in cases:
        if p != program or bits != encode(p, x):
            raise ValueError(f"Loading mismatch on {x!r}")
        actual, steps = run(table, bits, args.limit)
        complement = "" if not x else ("0" if x[-1] == "1" else "1")
        if expected != complement or actual != expected:
            raise ValueError(f"Output mismatch on {x!r}, got {actual!r}, expected {complement!r}")
        print(f"{x},{len(bits)},{steps},{expected},{actual}")
    print(f"All {len(cases)} loading and output checks passed.")


if __name__ == "__main__":
    main()
