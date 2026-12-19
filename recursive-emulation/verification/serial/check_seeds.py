"""Cross-check literal compiler output against independent Lean definitions.

Run after 'lake build +DepthBisim +DepthCache' from the recursive project root with
    lake env python3 -B verification/serial/check_seeds.py
"""
from pathlib import Path
import json
import os
import subprocess
import tempfile

from compile_s import compile_s, direct, save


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


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        samples(directory)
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
