# Pure S computation under standard parallel reduction

**Markus Baumann** · [Ten-page paper](recursive-emulation/referee/main.pdf) · [Lean statement](recursive-emulation/formal/StandardSpec.lean) · [Proof guide](recursive-emulation/Standard.md) · [Download all papers and proofs](recursive-emulation/Pure_S_Universality_with_Lean.zip) · [Replay](recursive-emulation/verification/REPLAY.md)

Every snapshot that reports a word is correct, under **every sequence of ordinary S contractions**. Every later snapshot reports the same word. For defined inputs the report eventually appears under parallel innermost reduction, parallel outermost reduction and repeated complete developments. These orders need no priority table.

[Theorem 1](recursive-emulation/referee/main.pdf#page=2) characterizes the partial recursive word functions exactly. Print a fixed prefix, substitute one of two fixed blocks for each input bit, and append a suffix chosen once per function. A fixed finite tree automaton detects completion. A finite control follows one descending path and emits the output bits in order. The order and reader are identical for all programs.

| Question | Checked statement |
| --- | --- |
| What is the smallest statement to review? | [StandardS.parallel_innermost](recursive-emulation/formal/StandardCorollaries.lean) gives the equivalence using parallel innermost alone. [StandardS.verified](recursive-emulation/formal/StandardCorollaries.lean) includes safety and the uniform bound. |
| Can the order change? | [Yes](recursive-emulation/formal/StandardDynamic.lean). A single bound per defined computation works for arbitrary maximal disjoint rounds with any finite additional contractions. |
| Do ordinary individual steps suffice? | [Yes under a sufficient fairness condition](recursive-emulation/formal/StandardFairSpec.lean). No innermost redex may stay unchanged forever at the same address. [Proof](recursive-emulation/formal/StandardFair.lean). An unfair path can starve the computation. |
| Can one read a deterministic run in the unrestricted branching seed? | [Yes](recursive-emulation/formal/BranchHistory.lean). Duplicate each instruction. One fixed arm recovers a growing configuration prefix. The final word has a separate finite reader on the same seed. |
| What does the observer see? | A finite labeling of the tree and one path. Only the matching command responds at the designated probe. The [worked example](recursive-emulation/referee/main.pdf#page=4) also finds other commands away from that probe. |

The [Wolfram Language router](recursive-emulation/verification/wolfram/README.md) checks both parallel strategies. The [end-to-end Wolfram Language examples](recursive-emulation/verification/serial/Paths.wls) compile and execute a two-state machine under the separate serial order. The recorded Wolfram Language runs used Mathics3. No licensed Wolfram kernel was available.

**Scope.** The parallel theorem uses a regular tree detector. The ten-bit substring test belongs to the serial construction. Single-valued branching with incompatible futures faces a [confluence obstruction](recursive-emulation/formal/DepthLimits.lean). Conventional leftmost-outermost reduction with a regular detector on other seeds remains open here. The paper compares prior submissions on page 10. Prize priority and acceptance remain for the committee.

## Technical companion on serial reduction and branching

**Markus Baumann** · [Read the 54-page paper](recursive-emulation/depth-paper/main.pdf) · [Download the papers, Lean proofs and examples](recursive-emulation/Pure_S_Universality_with_Lean.zip) · [Replay the proof](recursive-emulation/verification/REPLAY.md)

The only rewrite rule is $S\,a\,b\,x\longrightarrow (a\,x)(b\,x)$. Can a computation run one instruction at a time even though every rewrite keeps both arms?

**One fixed serial innermost order suffices.** At each fork it prefers a child according to the depth modulo 290, falling back when that child is normal. Equivalently, contract the [first redex in a fixed order on addresses](recursive-emulation/formal/DepthAddress.lean). The period is fixed before the program and input. For every partial computable function on binary words there is a program for which the substring `1110101000` in prefix syntax occurs exactly on defined inputs. At the first appearance a fixed sliding-window decoder already returns the value. It stays correct forever on this orbit. The [formal theorem](recursive-emulation/formal/InterpExplicit.lean) specifies a 21-state encoder and a one-pass decoder.

**Only the redex is needed.** The [local observation theorem](recursive-emulation/formal/DepthLocal.lean) reads at most 23 bits from the redex already chosen for each contraction. The fixed prefix `1110110101000` signals a stop. A five-state reader gives exactly the same answer as the full scan, [at every step](recursive-emulation/formal/InterpOnline.lean).

The [forty-state interpreter](recursive-emulation/formal/InterpTable.lean) is fixed. Its [800 transitions](recursive-emulation/verification/serial/universal-word.csv) are available as a table. Only the binary words `program#input` vary. The proof that every partial computable function has a suitable program uses the existence of a finite universal source machine. That choice occurs entirely in the program bits.

**Where the choice occurs.** Delays in the stored symbols determine which directory row reduction enters. The [exclusivity theorem](recursive-emulation/formal/DepthExclusive.lean) counts applied instructions throughout the tree. Each transition has exactly one such occurrence, contracted on the next step. The other rows remain wrapped. The test for completion and the decoder have no role in selecting that step.

**All ordinary contractions.** A separate compiler for total binary-choice machines permits every S redex. A [single reader](recursive-emulation/formal/DepthRawFrame.lean) takes the current tree and returns all visible histories together with their configurations. The [exact trace theorem](recursive-emulation/formal/DepthRawSpectrum.lean) characterizes every sequence observable at strictly increasing times. All increasing sequences of correctly labelled finite rooted trees occur. The same holds if the witnessing path adds at most one history per step. See [the proof guide](recursive-emulation/Branching.md) and Sections 32–38 of the paper. A [runnable example](recursive-emulation/verification/branch_demo.py) checks seven isolated additions through [674,111 single contractions](recursive-emulation/checks/branch_demo.log).

**One state through a merge.** [Sections 39–42](recursive-emulation/depth-paper/main.pdf#page=39) give two exact criteria for readers of the current term and a [memory lower bound](recursive-emulation/formal/DepthMemory.lean). A single-valued, live and path-sound observer in general needs at least $2^n$ distinguishable memory states to preserve all $n$ choices on an irreversible writer. A [causal reader](recursive-emulation/formal/DepthCausal.lean) keeps the choice word, displays one configuration after every contraction, and can realize [every infinite stream fairly](recursive-emulation/formal/DepthCausalFair.lean).

**Observer separation under leftmost-outermost reduction.** [Sections 43–48](recursive-emulation/depth-paper/main.pdf#page=43) give a separate [simulation](recursive-emulation/formal/SpineUniversal.lean) with a one-state writer and a fixed deterministic pushdown observer. S generates pairs of rows of increasing length. The observer uses their timing to operate a counter in addition to its stack. On these exact seeds [every regular tree detector](recursive-emulation/formal/SpineRegular.lean) has a regular eventual-hit language. [Theorem 40](recursive-emulation/depth-paper/main.pdf#page=49) makes the observer [explicit](recursive-emulation/formal/ClosedUniversal.lean) with a 21-state writer. The source machine has 40 interpreter states and two loading states. Its [23,081 two-stack instructions](recursive-emulation/verification/closed/program.csv) are fixed across all programs. The [same separation](recursive-emulation/formal/ClosedRegular.lean) holds on this encoding. See the [proof guide and both examples](recursive-emulation/Leftmost.md).

| Question about the companion | Formal result |
| --- | --- |
| Is the order fixed across all programs? | [Closed period-290 theorem](recursive-emulation/formal/InterpExplicit.lean), [one-state variant with a fixed existential preamble](recursive-emulation/formal/InterpFixed.lean) |
| How much work do the interfaces do? | [One pass from left to right](recursive-emulation/formal/InterpLoader.lean) through `program#input` and [one pass](recursive-emulation/formal/DepthTransducer.lean) through the raw prefix word. The latter buffers at most nineteen prior bits. |
| How hard is eventual detection? | [Computably enumerable completeness at periods 290](recursive-emulation/formal/InterpIndex.lean) and [282](recursive-emulation/formal/InterpHaltWord.lean) and [comparison with copying under the same scheduler](recursive-emulation/formal/DepthControl.lean) |
| Can a single tree retain multiple futures? | [Exact finite cuts](recursive-emulation/formal/DepthGraph.lean) and [infinite runs](recursive-emulation/formal/DepthBranches.lean) under a specified interleaving relation |
| What if different paths merge? | [Exact configuration graph](recursive-emulation/formal/DepthBisim.lean) for the line relation, with a reader independent of the transition table |
| Which edges occur with no restriction? | The [graph of newly visible children](recursive-emulation/formal/DepthRawUniform.lean) is exactly the reachable configuration graph, even counting only singleton additions. Every infinite action stream lifts to one path. |
| How much does that reader do? | [At most one displayed vertex per S leaf](recursive-emulation/formal/DepthRawFrame.lean) and a [polynomial navigation and lookup budget](recursive-emulation/formal/DepthRawBudget.lean), valid also for malformed inputs |
| Must the display keep growing? | [Both a permanently silent and a development-fair continuation exist](recursive-emulation/formal/DepthRawFair.lean) after every finite prefix. Every fair continuation eventually displays every word. |
| Why distinguish a single configuration from a tree? | [Confluence obstruction](recursive-emulation/formal/DepthLimits.lean) to a live, single-valued simulation of arbitrary nondeterminism, even with all innermost choices |
| What happens to the period-290 seeds under leftmost-outermost reduction? | [No token appears](recursive-emulation/formal/DepthOrderGap.lean). For each fixed program, [any property of the finite-state trace](recursive-emulation/formal/InterpCompare.lean) gives a regular input language for the comparison family. |
| Which single-valued readers can survive all contractions? | [Common futures](recursive-emulation/formal/DepthRawDirected.lean) for weak soundness, [comparability](recursive-emulation/formal/DepthRawVisible.lean) for total visible agreement on chains and [one retained bit per choice](recursive-emulation/formal/DepthCausal.lean) in the general causal model |
| How large and how slow? | [Quadratic serial timing and unbounded step gaps](recursive-emulation/formal/DepthBounds.lean), [expanded and shared space](recursive-emulation/formal/DepthSpace.lean) |

The line and interleaving relations restrict the available innermost choices. The unrestricted tree theorem uses another seed and a simultaneous observation. It identifies equal machine configurations when counting edges. A raw contraction can reveal zero, one or several histories. Universality with a regular detector under conventional leftmost-outermost reduction remains open for other seed families. We make no claim of raw graph isomorphism, prize acceptance or priority.

### Run a computation

~~~sh
cd recursive-emulation/verification/serial
c++ -O3 -std=c++17 run_s.cpp -o run_s
python3 -B compile_s.py --machine carry.json -o increment.sdag
./run_s increment.sdag --slots 18 --limit 20000 --literal --trace
~~~

The example increments three to four, printed lowest bit first as `110` and `0010`. It uses 15,183 individual S contractions. The [executable guide](recursive-emulation/verification/serial/README.md) includes an explicit fixed interpreter, a [Wolfram Language implementation](recursive-emulation/verification/serial/DepthS.wl) and a binary machine with merging paths. For a direct run of the explicit theorem, try [the 83-bit program](recursive-emulation/verification/serial/README.md#the-binary-loader). [Lean comparisons](recursive-emulation/verification/serial/seeds.log) cover both tables and twelve example seeds.

### Run a program proved correct on all binary inputs

From the same directory run `python3 -B check_complement.py`. It uses [one 309-bit program](recursive-emulation/verification/serial/complement.bits). For every nonempty input the answer is the complement of the final bit. The empty input gives the empty word. [Lean proves these assertions](recursive-emulation/formal/InterpComplement.lean).

| Input | First stop after this many S contractions | Answer |
| --- | ---: | --- |
| `0` | 146,583,497 | `1` |
| `1` | 318,239,559 | `0` |

The [replay](recursive-emulation/verification/serial/complement.log) checks the transcript against the final tree and the time of every event against a separate tape simulation. The timing figures are measurements.

[Proof map](recursive-emulation/Serial.md) · [Checked theorem statements](recursive-emulation/checks/endpoint-types.log) · [Audit log](recursive-emulation/checks/audit.log) · [Executable tests](recursive-emulation/verification/serial/tests.log)

## Earlier parallel result — Universal computation by pure S reduction with a regular detector

**Markus Baumann** · [Read the 29-page preprint](recursive-emulation/paper/main.pdf) · [Download the paper, Lean sources and examples](recursive-emulation/Pure_S_Universality_with_Lean.zip) · [Inspect the reader theorem](recursive-emulation/formal/ReaderCertificate.lean)

Can a tree that keeps rewriting give a permanent answer? The only rule is

$$
S\,a\,b\,x \longrightarrow (a\,x)(b\,x).
$$

For every partial computable function on binary words, one program works for all inputs. One fixed reader works across all programs. Every answer it returns on a reachable tree is correct and survives every further contraction. Parallel innermost and parallel outermost reduction both eventually reveal the answer whenever one exists.

### What the parallel proof establishes

- **Input and output.** Each input bit contributes one of two fixed blocks to the seed, in reverse order. A finite tree automaton can recognize completion. The new word reader marks a single tree from the bottom up, follows one descending path and reverses the collected bits. Its cost is at most $4L-2$ units for a tree with $L$ leaves under the paper’s counting convention. No transition table, elapsed time or answer length is supplied at readout.
- **Time.** For a fixed table, a quadratic number of parallel rounds suffices to expose the first $k$ physical machine ticks. Counting rounds leaves the size of the tree unrestricted.
- **Branching.** A separate construction stores binary choices as histories in disjoint subtrees. From a designated representative, one can expose either next choice on its own. [The precise statement](recursive-emulation/Branching.md) distinguishes visible histories from individual S contractions.
- **Limits.** Only the matching row answers at the common probe. A focused lookup can leave alternatives untouched. Unrestricted reduction can still build every table candidate away from that probe. Single-step leftmost-outermost reduction starves the output on these seeds.

### Read and verify the parallel result

| Start here | What to look for |
| --- | --- |
| [Proof guide](recursive-emulation/Proof.md) | Gates, memory, repetition and the precise role of the observer. |
| [Original theorem](recursive-emulation/formal/PaperTheorem.lean) and [stronger reader specification](recursive-emulation/formal/LinearUniversality.lean) | Quantifiers over programs, words, reduction paths and the fixed reader. |
| [Fixed regular target](recursive-emulation/formal/LiveRegularTarget.lean) | Computably enumerable completeness on raw S syntax without a word decoder. |
| [Binary histories](recursive-emulation/formal/BranchExact.lean) | Exact reachability between the chosen representatives. |
| [Source and build guide](recursive-emulation/README.md) | Paper sources, module index and executable examples. |
| [Verification log](recursive-emulation/checks/audit.log) | Combined development, including the serial proof and earlier papers. |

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
