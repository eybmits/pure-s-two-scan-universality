"""Run one proved binary word twice. Compare every event against the cost recurrence."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from compile_s import binary, compile_s, pack, save
from tape_view import SYMBOLS
from test_serial import predicted
from universal import encode

HERE = Path(__file__).resolve().parent
LISTING = [("popR", 1, 0), ("popR", 2, 1), ("popR", None, 3),
           ("popR", 4, 5), ("pushL1", None, None), ("pushL0", None, None)]


def main():
    program = (HERE / "complement.bits").read_text(encoding="ascii").strip()
    if len(program) != 309 or program != pack(SYMBOLS[i] for i in encode(LISTING)[2]):
        raise ValueError("the listing and the 309-bit program differ")
    limit = 320_000_000
    print("Fixed 309-bit complement program, 162 slots, period 290.")
    with tempfile.TemporaryDirectory() as folder:
        prog = Path(folder) / "compact"
        seed = Path(folder) / "seed"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(HERE / "run_compact.cpp"), "-o", prog], check=True)
        for data in ("0", "1"):
            table, config = binary(program, data)
            n, entries = compile_s(table, config)
            save(seed, entries)
            # The reducer receives only an application tree, the capacity and a limit.
            result = json.loads(subprocess.check_output([prog, seed, str(n), str(limit), "--trace"]))
            times, tokens = predicted(table, config, n, limit)
            answer = str(1 - int(data))
            if (n != 162 or result["tokens"] != tokens or result["receipts"] != times
                    or not result["beacon"] or result["steps"] != times[-1]
                    or result["answer"] != answer or not tokens.endswith("S1" + answer + "T")):
                raise ValueError(f"mismatch on {data}")
            print(f"Input {data}, {len(entries)//2:,} pairs, {len(times):,} receipts, "
                  f"{times[-1]:,} contractions, frame {tokens[-4:]}, answer {answer}.")
    print("Each redex transcript matches the final tree. All event times match the independent tape runs.")


if __name__ == "__main__":
    main()
