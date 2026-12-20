# Replaying the combined proof

Start with [the short review](../Standard.md) and [the 142-line specification](../formal/StandardSpec.lean). After the build, `lake env lean verification/Review.lean` prints the main types and dependencies on axioms. The [full verification record](../checks/audit.log) covers the standard, serial, branching and observer separation results.

The checked endpoints are listed in [Endpoints.lean](Endpoints.lean). The source is in the parent folder under `formal/`. The supplied logs in `checks/` refer to the sources named in `checks/source-sha256.txt`.

Use Python 3.10 or later, Git, Lean 4.35.0 with Lake, leanchecker and leanexport, and Nanoda 0.4.19. Make the executables available on PATH. The mathlib revision and transitive dependencies are pinned in `lake-manifest.json`. The archive contains the local proof sources. It omits dependency checkouts, build products, the exported proof data and platform-specific binaries.

For a normal build and the exact theorem types, run these commands from the extracted project directory.

```sh
lake --reconfigure build
lake env lean verification/Endpoints.lean
lake env python3 -B verification/serial/check_seeds.py
```

The last command compares twelve seeds, the 309-bit program, both interpreter tables (800 word entries and 760 halting entries) and 415 initial tapes against Lean. It also checks the full result of 278 C++ steps against a Lean evaluation. For the two long examples run `python3 -B verification/serial/check_complement.py`. The reference evaluator, `DepthS.Reference.check_iff` and `DepthS.Interpreter.Shared.check_iff` are included in the exported proof. File reading, input tables and comparisons on the samples are executable tests. For the full proof check, use the following command. The first run may need to download the pinned packages.

```sh
python3 verify.py
```

For offline replay with an existing checkout of the pinned dependencies use the following command.

```sh
python3 verify.py --packages /absolute/path/to/.lake/packages --lean-bin /absolute/path/to/lean/bin
```

Use `--exporter` or `--nanoda` for alternative executable paths. The script creates a fresh local project, builds all local modules, verifies the dependency revisions and checks for tracked Lean or Lake configuration changes. It disables Git’s optional file monitor for the diff command so the check works without a background file-monitor process. The recorded validation used a cache of pinned dependencies. All 340 local modules were built from source and 653 endpoints were selected for export. Nanoda checked 18,103 declarations without errors. The 143-module, 251-endpoint figures in the earlier parallel paper describe the archived version of that paper.

The script checks the named theorem types and axiom lists. It replays the imports of `RecursiveResults` using `leanchecker --fresh --verbose`. It then exports the named declarations and dependencies for Nanoda. Only `propext`, `Classical.choice` and `Quot.sound` are permitted as axioms. The Nanoda step checks that each requested theorem was printed. Fresh logs go in `replay-checks/` by default.

The new serial and branching paper is in [depth-paper](../depth-paper/main.pdf). The [executable guide](serial/README.md) includes the machine format, the fixed interpreter, single-contraction runs and the configuration graph example. From the package root the following commands run the tests and independently regenerate the published examples.

```sh
cd verification/serial
python3 -B -m unittest -v
python3 -B examples.py > reproduced.log
cmp reproduced.log examples.log
cd ../..
```

These tests use Python 3.10+ and a C++17 compiler. The [serial guide](serial/README.md) includes the Wolfram Language end-to-end checks. For the standard parallel example run `python3 -B verification/wolfram/tests/compare.py verification` to compare the recorded Mathics output to an independent Python implementation. The [router guide](wolfram/README.md) gives the Wolfram Language commands.

For the ordinary leftmost-outermost construction, run the following in the project root after the Lake build. The export writes two CSVs in the current directory. Use a fresh checkout for this command.

```sh
python3 -B verification/lo_demo.py 01
python3 -B verification/lo_demo.py --test
lake env lean -s 65536 verification/closed/ProbeDemo.lean
lake env lean verification/closed/ExportLO.lean
cmp program.csv verification/closed/program.csv
cmp samples.csv verification/closed/samples.csv
python3 -B verification/closed/run_lo.py
```

[The guide](../Leftmost.md) distinguishes the two programs. The nine-instruction program replays single contractions. The exported 23,081-instruction table runs the fixed interpreter and tests the program and input encoding at the two-stack level.

The S equation is verified inside Lean. As a separate diagnostic, `python3 verification/check_matrix.py` compares the supplied matrix with the finite functions in `StarlingAlgebra.lean` and tests all triples. The matrix text is explanatory material. The Lean proof relies on its own definitions.

For the extra router diagnostic run `python3 verification/port_demo.py` from the package root. The script constructs a ground S tree for each of three probe inputs. It computes the whole parallel round under each of two strategies, uses the supplied guard matrix to navigate the resulting tree and checks the actual identity of the released command and environment. The example uses a one-bank instance with empty segment payload. Its Python implementation is separate from the Lean development. The numerical log is in `checks/port_demo.log`.

For the unrestricted branching example run `python3 -B verification/branch_demo.py`. Compare its output with [the reference log](../checks/branch_demo.log). It checks seven isolated crossings on one raw path through 674,111 single contractions. [The multiway guide](../Branching.md) distinguishes the example schedule and the reader.

The carry example and the sweep calculations can be run separately from the same directory.

```sh
python3 verification/live_demo.py 110
python3 verification/test_live_demo.py
python3 verification/check_sweep_bound.py
```

See [the demonstration](LIVE_DEMO.md) for the shared representation and [the timing supplement](SWEEP_BOUND.md) for the distinction between the hand bound and the Lean theorem. The Python checks apply to finite examples.
