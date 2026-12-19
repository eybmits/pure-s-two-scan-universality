# Universal computation by pure S reduction with a regular detector

**Markus Baumann** · [Read the 29-page preprint](recursive-emulation/paper/main.pdf) · [Download the paper, Lean sources and examples](recursive-emulation/Pure_S_Universality_with_Lean.zip) · [Inspect the reader theorem](recursive-emulation/formal/ReaderCertificate.lean)

Can a tree that keeps rewriting give a permanent answer? The only rule is

$$
S\,a\,b\,x \longrightarrow (a\,x)(b\,x).
$$

For every partial computable function on binary words, one program works for all inputs. One fixed reader works across all programs. Every answer it returns on a reachable tree is correct and survives every further contraction. Parallel innermost and parallel outermost reduction both eventually reveal the answer whenever one exists.

## What the proof establishes

- **Input and output.** Each input bit contributes one of two fixed blocks to the seed, in reverse order. A finite tree automaton can recognize completion. The new word reader marks a single tree from the bottom up, follows one descending path and reverses the collected bits. Its cost is at most $4L-2$ units for a tree with $L$ leaves under the paper’s counting convention. No transition table, elapsed time or answer length is supplied at readout.
- **Time.** For a fixed table, a quadratic number of parallel rounds suffices to expose the first $k$ physical machine ticks. Counting rounds leaves the size of the tree unrestricted.
- **Branching.** A separate construction stores binary choices as histories in disjoint subtrees. From a designated representative, one can expose either next choice on its own. [The precise statement](recursive-emulation/Branching.md) distinguishes visible histories from individual S contractions.
- **Limits.** Only the matching row answers at the common probe. A focused lookup can leave alternatives untouched. Unrestricted reduction can still build every table candidate away from that probe. Single-step leftmost-outermost reduction starves the output on these seeds.

## Read and verify

| Start here | What to look for |
| --- | --- |
| [Proof guide](recursive-emulation/Proof.md) | Gates, memory, repetition and the precise role of the observer. |
| [Original theorem](recursive-emulation/formal/PaperTheorem.lean) and [stronger reader specification](recursive-emulation/formal/LinearUniversality.lean) | Quantifiers over programs, words, reduction paths and the fixed reader. |
| [Fixed regular target](recursive-emulation/formal/LiveRegularTarget.lean) | Computably enumerable completeness on raw S syntax without a word decoder. |
| [Binary histories](recursive-emulation/formal/BranchExact.lean) | Exact reachability between the chosen representatives. |
| [Source and build guide](recursive-emulation/README.md) | Paper sources, module index and executable examples. |
| [Verification log](recursive-emulation/checks/audit.log) | Clean build of 143 local Lean modules, fresh kernel replay and 12,341 declarations checked by Nanoda. |

Run the two-state carry machine from the repository root with Python 3.10 or later.

```sh
python3 recursive-emulation/verification/live_demo.py 110
python3 recursive-emulation/verification/test_live_demo.py
```

With the least significant bit first, `110` represents 3. Both schedules yield `0010`, representing 4 with an extra carry position. The [example](recursive-emulation/verification/LIVE_DEMO.md) uses shared subtrees. The universal machine in the theorem is obtained by an existence proof. For the full Lean and Nanoda checks follow the [replay instructions](recursive-emulation/verification/REPLAY.md). To verify the distributed files run `shasum -a 256 -c SHA256SUMS` from the repository root.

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
