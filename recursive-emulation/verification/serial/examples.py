"""Run all examples from the paper and print a reproducible transcript."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def run(*args):
    print(subprocess.check_output(args, cwd=HERE, text=True), end="")


def python(file, *args):
    run(sys.executable, "-B", file, *args)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        prog = Path(tmp) / "run_s"
        seed = Path(tmp) / "seed"
        run(os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "run_s.cpp", "-o", prog)
        for tag, n, limit, source in (
            ("tiny", 22, 20000, ["--machine", "tiny.json"]),
            ("carry", 18, 20000, ["--machine", "carry.json"]),
            ("flip 0", 162, 6000000, ["--guest", "flip.json", "--input", "0"]),
            ("flip 1", 162, 6000000, ["--guest", "flip.json", "--input", "1"]),
            ("flip 0 halt only", 154, 700000, ["--guest", "flip.json", "--input", "0", "--halt-only"]),
        ):
            print(tag)
            python("compile_s.py", *source, "-o", seed)
            run(prog, seed, "--slots", str(n), "--limit", str(limit), "--literal", "--trace")
        print("fixed binary loader")
        python("compile_s.py", "--program",
               "11111111111111110111111111011111111011111011111111111111111011111111011111111011110",
               "--input", "101", "-o", seed)
        run(prog, seed, "--slots", "162", "--limit", "360000", "--literal", "--forward")
        print("binary branching")
        python("compile_s.py", "--machine", "branches.json", "-o", seed)
        python("run_forks.py", seed, "--slots", "10", "--line", "010110")
        python("run_forks.py", seed, "--slots", "10", "--cut", "0", "1", "11", "01", "00", "10")
        print("configuration graph")
        python("compile_s.py", "--machine", "merge.json", "--vertices", "-o", seed)
        for w in ("000", "110"):
            python("run_forks.py", seed, "--slots", "14", "--vertices", "--line", w)


if __name__ == "__main__":
    main()
