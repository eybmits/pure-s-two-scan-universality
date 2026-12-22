#!/usr/bin/env python3
"""Checks the formal proof of the paper from its sources and writes certificate.log.

    python3 check.py [--packages DIR] [--lean-bin DIR] [--exporter PROGRAM] [--nanoda PROGRAM]

1. copies recursive-emulation/formal to an empty directory and compiles MainTheorems there,
2. compares all dependencies with the pinned revisions,
3. checks that the nine results use only the three standard axioms,
4. replays the compiled proof in a fresh Lean kernel (leanchecker --fresh),
5. exports the nine results and checks them with the independent checker nanoda.

--packages names an existing .lake/packages with the pinned dependencies. Without it Lake
downloads them. All programs are taken from the Lean distribution. With --no-nanoda step 5
is left out."""
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[2] / "recursive-emulation"
HERE = Path(__file__).resolve().parent
MODULE = "MainTheorems"
RESULTS = {"theorem1": "Theorem1", "addendum": "Addendum", "corollary2": "Corollary2",
           "theorem3": "Theorem3", "theorem4": "Theorem4", "proposition5": "Proposition5",
           "orders": "Orders", "reader_regular": "ReaderRegular", "confluence": "Confluence"}
NAMES = ["StandardS." + name for name in RESULTS]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def run(command, cwd, env, stdout=subprocess.PIPE):
    p = subprocess.run([str(c) for c in command], cwd=cwd, env=env, stdout=stdout,
                       stderr=subprocess.STDOUT if stdout == subprocess.PIPE else subprocess.PIPE,
                       text=stdout == subprocess.PIPE)
    if p.returncode:
        raise SystemExit("%s failed:\n%s" % (" ".join(map(str, command)), p.stdout or p.stderr))
    return p.stdout

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--packages", type=Path)
    p.add_argument("--lean-bin", type=Path)
    p.add_argument("--exporter", default="leanexport")
    p.add_argument("--nanoda", default="nanoda_bin")
    p.add_argument("--no-nanoda", action="store_true")
    p.add_argument("--out", type=Path, default=HERE)
    a = p.parse_args()
    env = dict(os.environ)
    for name in ("LEAN_PATH", "LEAN_SRC_PATH"):      # nothing that was compiled before may be used
        env.pop(name, None)
    if a.lean_bin:
        env["PATH"] = f"{a.lean_bin.resolve()}{os.pathsep}{env['PATH']}"
    prefix = Path(run(["lean", "--print-prefix"], PROJECT, env).strip())
    env["PATH"] = f"{prefix / 'bin'}{os.pathsep}{env['PATH']}"      # leanchecker, leanexport, nanoda_bin
    log = []
    def say(line):
        print(line, flush=True); log.append(line)

    version = run(["lean", "--version"], PROJECT, env).strip()
    pinned = (PROJECT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {pinned}," not in version:
        raise SystemExit(f"Lean {pinned} is needed, but this is {version}")
    say(version)
    nanoda = None if a.no_nanoda else run([a.nanoda, "--help"], PROJECT, env).splitlines()[0]
    sources = sorted((PROJECT / "formal").glob("*.lean"))
    for path in sources:
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(?:private\s+)?axiom\s", path.read_text(), re.M):
            raise SystemExit(f"unchecked construct in {path.name}")
    listing = "".join(f"{sha(f)}  {f.name}\n" for f in sources)
    say(f"{len(sources)} source files, SHA-256 of their list of checksums {hashlib.sha256(listing.encode()).hexdigest()}")
    for name in ("StandardSpec.lean", "MainSpec.lean", "MainTheorems.lean"):
        say(f"SHA-256 {sha(PROJECT / 'formal' / name)}  {name}")

    with tempfile.TemporaryDirectory(prefix="s-universal-") as scratch:
        fresh = Path(scratch)
        shutil.copytree(PROJECT / "formal", fresh / "formal")
        for name in ("lakefile.lean", "lake-manifest.json", "lean-toolchain"):
            shutil.copy2(PROJECT / name, fresh / name)
        if a.packages:
            (fresh / ".lake").mkdir()
            (fresh / ".lake/packages").symlink_to(a.packages.resolve(), target_is_directory=True)
        build = run(["lake", "--reconfigure", "build", MODULE], fresh, env)
        say(f"built {MODULE} from its sources: {build.strip().splitlines()[-1]}")

        for entry in json.loads((fresh / "lake-manifest.json").read_text())["packages"]:
            where = fresh / ".lake/packages" / entry["name"]
            if run(["git", "-C", where, "rev-parse", "HEAD"], fresh, env).strip() != entry["rev"]:
                raise SystemExit(f"wrong revision of {entry['name']}")
            if run(["git", "-c", "core.fsmonitor=false", "-C", where, "diff", "--name-only", "HEAD",
                    "--", "*.lean", "lakefile.*"], fresh, env).strip():
                raise SystemExit(f"modified sources in {entry['name']}")
            say(f"dependency {entry['name']} {entry['rev']}")

        report = fresh / "Report.lean"
        report.write_text(f"import {MODULE}\n" + "".join(
            f"example : StandardS.{s} := StandardS.{t}\n#print axioms StandardS.{t}\n" for t, s in RESULTS.items()))
        text = " ".join(run(["lake", "env", "lean", "Report.lean"], fresh, env).split())
        found = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", text))
        if set(found) != set(NAMES) or "error" in text:
            raise SystemExit("unexpected report:\n" + text)
        for name in NAMES:
            used = set(found[name].replace(",", " ").split())
            if not used <= AXIOMS:
                raise SystemExit(f"{name} uses {used}")
            say(f"{name}: axioms {', '.join(sorted(used))}")

        run(["lake", "env", "leanchecker", "--fresh", MODULE], fresh, env)
        say(f"leanchecker --fresh {MODULE}: no errors")

        if not a.no_nanoda:
            export = fresh / "export.ndjson"
            with export.open("wb") as f:
                run(["lake", "env", a.exporter, MODULE, "--", *NAMES], fresh, env, stdout=f)
            say(f"export of the nine results: {export.stat().st_size} bytes, SHA-256 {sha(export)}")
            statements = fresh / "statements.txt"; statements.touch()
            (fresh / "nanoda.json").write_text(json.dumps({
                "export_file_path": str(export), "permitted_axioms": sorted(AXIOMS),
                "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
                "pp_declars": NAMES, "pp_output_path": str(statements),
                "pp_options": {"proofs": False, "width": 100}, "print_success_message": True}))
            answer = run([a.nanoda, "nanoda.json"], fresh, env).strip()
            printed = statements.read_text()
            if "with no errors" not in answer or any(f"theorem {n} :" not in printed for n in NAMES):
                raise SystemExit("nanoda: " + answer)
            say(f"{nanoda}: {answer}")
    say("All checks passed." if nanoda else "All checks except nanoda passed.")
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / "certificate.log").write_text("\n".join(log) + "\n")

if __name__ == "__main__":
    main()
