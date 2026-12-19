"""Cross-check literal compiler output against independent Lean definitions.

Run after 'lake build +DepthBisim +DepthCache +InterpShared +InterpHaltPost +InterpComplement' from the recursive project root with
    lake env python3 -B verification/serial/check_seeds.py
"""
from pathlib import Path
import itertools
import json
import os
import subprocess
import tempfile

from compile_s import binary, compile_s, direct, interpreter, pack, save


HERE = Path(__file__).resolve().parent


def samples(directory):
    _, edges = compile_s([[(0, 0, 0, 0)]], (0, 1, [], []))
    save(directory / "wl.sdag", edges)
    for name in ("tiny", "carry", "branches", "vertices", "merge"):
        source = "branches" if name == "vertices" else name
        spec = json.loads((HERE / (source + ".json")).read_text())
        table, config = direct(spec)
        other = direct(dict(spec, table=spec["second"]))[0] if "second" in spec else None
        _, edges = compile_s(table, config, second=other, vertices=name in ("vertices", "merge"))
        save(directory / (name + ".sdag"), edges)


def interpreter_cases(directory):
    """Both entire Mealy tables and 415 assembled initial configurations."""
    machine = json.loads((HERE / "flip.json").read_text())
    for bit in "01":
        table, config = interpreter(machine, bit)
        n, edges = compile_s(table, config)
        if n != 162:
            raise ValueError("unexpected interpreter capacity")
        save(directory / f"flip{bit}.sdag", edges)

    short, config = interpreter(machine, "0", report=False)
    n, edges = compile_s(short, config)
    if n != 154:
        raise ValueError("unexpected halt-only capacity")
    save(directory / "halt0.sdag", edges)
    p = pack(("pushL0", "^", "!", ".", "pushL1", "!", "!", "#"))
    _, edges = compile_s(*binary(p, "101"))
    save(directory / "loader.sdag", edges)
    program = (HERE / "complement.bits").read_bytes()
    (directory / "complement.bits").write_bytes(program)
    for bit in "01":
        _, edges = compile_s(*binary(program.decode("ascii").strip(), bit))
        save(directory / f"complement{bit}.sdag", edges)
    actions = [None] + [list(row) for row in itertools.product((None, 0), (0, 1), "LR")]
    guests = [[list(pair)] for pair in itertools.product(actions, repeat=2)]
    guests.append(json.loads((HERE / "reverse.json").read_text()))
    guests.append([[[1, 1, "R"], [2, 0, "L"]],
                   [[2, 0, "L"], [0, 1, "L"]],
                   [[0, 1, "R"], [1, 0, "R"]]])
    rows = [entry for row in table + short for entry in row]
    for guest in guests:
        for bits in ("", "1", "01", "10", "1001"):
            physical, (q, d, focus, other) = interpreter(guest, bits)
            if physical != table:
                raise ValueError("guest-dependent interpreter")
            rows.append((q, d, len(focus), *focus, *other))
    (directory / "interpreter.txt").write_text(
        "".join(",".join(map(str, row)) + "\n" for row in rows), encoding="ascii")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        samples(directory)
        interpreter_cases(directory)
        prog = directory / "run_s"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(HERE / "run_s.cpp"), "-o", prog], check=True)
        status = json.loads(subprocess.check_output(
            [prog, directory / "wl.sdag", "--slots", "6", "--limit", "278",
             "--check-each", "--literal", "--snapshot", directory / "final.sdag"]))
        if status["steps"] != 278 or status["tokens"] != "T":
            raise ValueError("unexpected first event")
        subprocess.run(["lean", "--run", str(HERE / "CheckSeeds.lean"), tmp], check=True)


if __name__ == "__main__":
    main()
