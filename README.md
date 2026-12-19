# Universal computation by pure S reduction with a regular detector

**Markus Baumann** · [Read the preprint (PDF)](recursive-emulation/paper/main.pdf) · [Download the paper and Lean project (ZIP)](recursive-emulation/Pure_S_Universality_with_Lean.zip) · [Inspect the main theorem](recursive-emulation/formal/PaperTheorem.lean)

Can we recognize a completed computation in a tree that keeps rewriting? The only rule is

$$
S\,a\,b\,x \longrightarrow (a\,x)(b\,x).
$$

For every partial computable function on binary words, one program works for all inputs. A fixed finite tree automaton detects completion. On every reachable tree it accepts, a separate reader recovers the correct word. Further reductions preserve that answer. Both parallel innermost and parallel outermost reduction eventually expose every finite prefix of the simulated deterministic computation.

**What the observer does.** Figure 1 on page 6 shows three rows of gates. A fixed probe at depth four succeeds in exactly one row. The same principle locates the next configuration without choosing which S contraction to perform. Proposition 12 explains the limit of this construction. At other positions and times, the applied table can assemble candidates for every row. The theorem concerns deterministic emulation with the specified observer.

## Read and verify the proof

| Start here | What to look for |
| --- | --- |
| [Proof guide](recursive-emulation/Proof.md) | How the common probe, two stacks and recursive calls work. |
| [Theorem 1 in Lean](recursive-emulation/formal/PaperTheorem.lean) | The same machine, input convention, detector and word reader for every program. |
| [Source and build guide](recursive-emulation/README.md) | The LaTeX source, the Lean modules and how to rebuild the PDF. |
| [Verification log](recursive-emulation/checks/audit.log) | Lean 4.35.0 kernel replay, axiom reports and the Nanoda check of 11,729 declarations. |

Run the three-row example and check the finite algebra from the repository root with Python 3.10 or later.

```sh
python3 recursive-emulation/verification/port_demo.py
python3 recursive-emulation/verification/check_matrix.py
```

The example tests one part of the construction. The universal machine is obtained by an existence proof. For the full Lean and Nanoda replay, follow the [replay instructions](recursive-emulation/verification/REPLAY.md) from inside `recursive-emulation/`. To verify the distributed files from the repository root, run `shasum -a 256 -c SHA256SUMS`.

## Earlier direct emulation

[*Direct Simulation of Turing Machines by Parallel Innermost S-Reduction*](direct-emulation/Direct_S_Emulation.pdf)

Under a fixed parallel innermost strategy, a term built from the S combinator and application produces successive configurations of a deterministic Turing machine. Each next configuration appears inside the subtree that encoded its predecessor. A fixed finite-state reader locates the checkpoints, including on infinite runs.

The [complete submission ZIP](direct-emulation/Direct_S_Emulation_Submission.zip) contains the manuscript, proof archive and cover letter. Each file is also available separately below.

| File | Contents |
| --- | --- |
| [Manuscript](direct-emulation/Direct_S_Emulation.pdf) | Six-page paper and a one-page appendix proving how the reader locates each checkpoint. |
| [Proof archive](direct-emulation/Direct_S_Emulation_Proof.zip) | Lean and LaTeX sources, verification logs, runnable example, size measurements and the earlier two-scan paper. |
| [Cover letter](direct-emulation/Submission.txt) | Submission statement and relation to the earlier paper. |

To see three machine steps, run these commands from the repository root with Python 3.10 or later.

```sh
demo_dir=$(mktemp -d)
unzip -q direct-emulation/Direct_S_Emulation_Proof.zip -d "$demo_dir"
cd "$demo_dir"
python3 canonical_demo.py
```

For this earlier proof, follow `verification/REPLAY.md` inside the extracted direct-emulation archive.

## Earlier two-scan paper

[*Universal Computation with the S Combinator under Parallel Innermost Reduction*](submission/Pure_S_Universality.pdf) establishes input–output universality by generating candidate computation histories and aligning tape cells for a finite-state check. The [two-scan guide](TWO_SCAN.md) documents the proof sources in `formal/`, the examples and the verification workflow for that paper.
