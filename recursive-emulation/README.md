# Pure S computation under standard parallel reduction

**Markus Baumann** · [Ten-page paper](referee/main.pdf) · [Lean statement](formal/StandardSpec.lean) · [Proof guide](Standard.md) · [Download all papers and proofs](Pure_S_Universality_with_Lean.zip) · [Replay](verification/REPLAY.md)

Every snapshot that reports a word is correct, under **every sequence of ordinary S contractions**. Every later snapshot reports the same word. For defined inputs the report eventually appears under parallel innermost reduction, parallel outermost reduction and repeated complete developments. These orders need no priority table.

[Theorem 1](referee/main.pdf#page=2) characterizes the partial recursive word functions exactly. Print a fixed prefix, substitute one of two fixed blocks for each input bit, and append a suffix chosen once per function. A fixed finite tree automaton detects completion. A finite control follows one descending path and emits the output bits in order. The order and reader are identical for all programs.

| Question | Checked statement |
| --- | --- |
| What is the smallest statement to review? | [StandardS.parallel_innermost](formal/StandardCorollaries.lean) gives the equivalence using parallel innermost alone. [StandardS.verified](formal/StandardCorollaries.lean) includes safety and the uniform bound. |
| Can the order change? | [Yes](formal/StandardDynamic.lean). A single bound per defined computation works for arbitrary maximal disjoint rounds with any finite additional contractions. |
| Do ordinary individual steps suffice? | [Yes under a sufficient fairness condition](formal/StandardFairSpec.lean). No innermost redex may stay unchanged forever at the same address. [Proof](formal/StandardFair.lean). An unfair path can starve the computation. |
| Can one read a deterministic run in the unrestricted branching seed? | [Yes](formal/BranchHistory.lean). Duplicate each instruction. One fixed arm recovers a growing configuration prefix. The final word has a separate finite reader on the same seed. |
| What does the observer see? | A finite labeling of the tree and one path. Only the matching command responds at the designated probe. The [worked example](referee/main.pdf#page=4) also finds other commands away from that probe. |

The [Wolfram Language router](verification/wolfram/README.md) checks both parallel strategies. The [end-to-end Wolfram Language examples](verification/serial/Paths.wls) compile and execute a two-state machine under the separate serial order. The recorded Wolfram Language runs used Mathics3. No licensed Wolfram kernel was available.

**Scope.** The parallel theorem uses a regular tree detector. The ten-bit substring test belongs to the serial construction. Single-valued branching with incompatible futures faces a [confluence obstruction](formal/DepthLimits.lean). Conventional leftmost-outermost reduction with a regular detector on other seeds remains open here. The paper compares prior submissions on page 10. Prize priority and acceptance remain for the committee.

## Serial and branching companion

The [serial and branching paper](depth-paper/main.pdf) presents a compiler using one innermost S contraction per step. The [explicit theorem](formal/InterpExplicit.lean) uses one order of period 290 for every program. A [21-state encoder](formal/InterpLoader.lean) reads `program#input` and a finite-state transducer reads the tree in prefix syntax. The [fixed forty-state interpreter](formal/InterpTable.lean) also runs the binary guest examples. The [five-state reader](formal/InterpOnline.lean) also recovers the answer solely from the beginnings of the chosen redexes. See the [complete 309-bit example](formal/InterpComplement.lean). The [formal proof map](Serial.md) links the mechanism, whole-tree exclusivity, literal detector, time bounds, finite and infinite branches, exact configuration quotient and the confluence obstruction. [Run the new examples](verification/serial/README.md) with Python 3 and C++17 or inspect the [Wolfram Language package](verification/serial/DepthS.wl).

**Unrestricted multiway result.** Sections 32–38 of the same paper use a separate seed. With every S contraction allowed, the [reader](formal/DepthRawFrame.lean) takes a single term and displays all currently visible configurations together. Their histories form a finite rooted tree. [Exact traces](formal/DepthRawSpectrum.lean), [single-contraction events and path lifting](formal/DepthRawUniform.lean), [fairness](formal/DepthRawFair.lean) and a [polynomial budget](formal/DepthRawBudget.lean) are proved for this reader. The [multiway guide](Branching.md) gives the quantifiers and limitations.

**New results on order and memory.** [Sections 39–42](depth-paper/main.pdf#page=39) classify single-valued readers under unrestricted reduction. The [causal construction](formal/DepthCausalFair.lean) uses one bit of persistent memory per action. [Sections 43–48](depth-paper/main.pdf#page=43) treat ordinary leftmost-outermost reduction on another seed. The [fixed pushdown observer](formal/SpineUniversal.lean) computes all partial computable word functions while [all regular tree detectors on these seeds](formal/SpineRegular.lean) have regular eventual-hit languages. [Sections 49–50](depth-paper/main.pdf#page=49) give the [explicit observer](formal/ClosedUniversal.lean), an exported instruction table and a second [separation theorem](formal/ClosedRegular.lean). [Try both examples](Leftmost.md).

The [combined proof archive](Pure_S_Universality_with_Lean.zip) includes the three papers, source, check logs and diagnostics in this directory. The [replay guide](verification/REPLAY.md) describes the pinned build and independent checking. To typeset the serial paper, keep the Lean sources in place and run the following from the project root.

~~~sh
cd depth-paper
latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error main.tex
~~~

The remainder of this guide describes the earlier **parallel** compiler. It has a different observation rule. The off-position alternatives described below concern that compiler. Section 10 of the serial companion proves whole-tree exclusivity for the new serial construction.

## Earlier paper — Universal computation by pure S reduction with a regular detector

[Read the paper](paper/main.pdf) · [Inspect the reader theorem](formal/ReaderCertificate.lean) · [Review the verification log](checks/audit.log)

## Reading guide

Start with the three rows in Figure 1 on page 6. The open gate in each row is at a different depth. Only one opens at the common probe. Sections 7–11 turn that idea into a computation that can repeat indefinitely. Sections 12–15 construct the observer and prove the input/output theorem. Proposition 12 on page 16 explains precisely what can happen away from the probed positions.

Appendix A prints the statement directly from the Lean source. The file [PaperTheorem.lean](formal/PaperTheorem.lean) includes the complete proof of `Paper.main`. Use the section references in the paper to find each intermediate lemma. Sections 17–24 cover the new reader, the time bound, input encoding, focused lookup, binary histories, evaluation order and the executable example. Appendix B prints the stronger specification and certificate. The earlier guarded and multiway results retain their own observation rules.

## Building the paper

The PDF is ready to read. To rebuild with Python 3 and a full TeX Live installation, start in this directory and run the following commands. The recorded build used TeX Live 2025.

~~~sh
cd paper
python3 make_table.py
latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error main.tex
~~~

The result is in `paper/build/main.pdf`. Keep the `formal` and `verification` directories beside `paper`. The Python script checks and regenerates the compressed multiplication table. LaTeX reads the Lean source directly for Appendix A.

## Checking the package

From the project directory, `shasum -a 256 -c SHA256SUMS.txt` checks all archived files against the included manifest. For a proof replay, use [the verification instructions](verification/REPLAY.md). The project includes the local Lean sources and dependency pins. External tools and dependencies must be available separately.

## The construction

The recursive step is proved for a precise observation rule. A fixed locator follows protected forks in a reducing S tree. It reaches a real subtree representing the next configuration and repeats there for arbitrarily many steps. It never consults a transition table or decodes the stored state and tape symbols to find that subtree. The detector for a completed computation is a finite bottom-up tree automaton.

**The scope matters.** A wrong row cannot report an answer at its designated port. Other positions in the raw tree can still contain that row's candidate. This package proves both statements. For this compiler every tag pair can be exposed somewhere by unrestricted reduction. A compiler that globally prevents such candidates would need a different argument.

[Read the proof guide](Proof.md) · [See the exact theorem statements](checks/endpoint-types.log) · [Replay the checks](verification/REPLAY.md)

## Main results

For a fixed finite universal machine, let $E(p,x)$ be the compiled term, $A$ the regular detector and $D$ the output reader. For every partial computable function $f$ on bit strings, one program $p$ works for all inputs and outputs.

$$
f(x)=y \quad\Longleftrightarrow\quad
\exists t\; [E(p,x)\to_S^* t \;\land\; A(t) \;\land\; D(t)=y].
$$

Reaching the detector alone is equivalent to definedness. Every sufficiently late tree on either parallel schedule gives the correct answer when one exists. A divergent input never produces an accepted tree. Seed size is at most $a+b(|p|+|x|)$, with constants depending on the fixed machine.

| What to inspect | Lean declaration and source |
|---|---|
| Theorem 1 with the same witness for all path statements | [Paper.Correct and Paper.main](formal/PaperTheorem.lean) |
| All functions with a regular detector and the value on the very same tree | [Live.Universal.regular_universality](formal/LiveDomain.lean) |
| The recursive step, including the next memory access | [Live.one_step](formal/LiveNext.lean) |
| One orbit with all finite prefixes recoverable | [Live.recursive_orbit and Live.read_prefix](formal/LiveOrbit.lean) |
| Correct physical subtrees and persistence under later contractions | [Live.physical_call, Live.persist and Live.fair_prefix](formal/LiveFair.lean) |
| Equal observable trees give the same physical address | [Live.same_address and Live.Flow.marker_independence](formal/LivePassive.lean) |
| Finite-state selector construction and acceptance | [Live.Simple](formal/LiveMachine.lean) and [Live.detect_regular](formal/LiveRegular.lean) |
| Linear size and a bounded reader, including development-fair paths | [Live.Universal.recursive_universality](formal/LiveResult.lean) |
| Common port succeeds exactly for the matching row | [Live.row_link and Live.row_block](formal/LiveRouter.lean) |
| What happens away from those ports | [Live.Limits.every_entry_physical](formal/LiveLimit.lean) |

## Extensions

| Result | Lean sources |
|---|---|
| A finite transducer fixed before the choice of function, with a linear charge on one explicit tree | [Specification](formal/LinearUniversality.lean), [cost](formal/FiniteReader.lean), [regular predicates](formal/WordRegular.lean), [combined theorem](formal/ReaderCertificate.lean) |
| The output as a sequence of positive probes ending in a blank | [Stream theorem](formal/StreamTheorem.lean) and [word parser](formal/WordParser.lean) |
| One fixed regular target on raw input syntax | [Reachability and separation](formal/LiveRegularTarget.lean) |
| Quadratic bound in physical ticks for any admissible sweep | [TimeOrbit](formal/TimeOrbit.lean) |
| Focused lookups and the limit of unrestricted reduction | [DemandSwitch](formal/DemandSwitch.lean) and [DemandOrbit](formal/DemandOrbit.lean) |
| Independent extensions of visible binary histories | [BranchExact](formal/BranchExact.lean) and the [branching guide](Branching.md) |
| Single-step leftmost-outermost starvation on these seeds | [HeadOrder](formal/HeadOrder.lean) |

## Run the carry machine

```sh
python3 verification/live_demo.py 110
python3 verification/test_live_demo.py
python3 verification/check_sweep_bound.py
```

The [two-state example](verification/LIVE_DEMO.md) adds one to a little-endian bit string. The [test log](checks/test_live_demo.log) covers all eight three-bit inputs, an empty tape, a direction change and a control that never signals during the test. The [timing note](verification/SWEEP_BOUND.md) gives a sharper hand bound, separate from the bound checked in Lean. The Python experiments are independent diagnostics.

## Run the small example

From this directory, run `python3 verification/port_demo.py` with standard Python 3.10 or later. This exercises the three-row routing mechanism with a minimal environment. It uses just S and application and contracts the whole tree under both parallel schedules. The six cases are a diagnostic for the gate mechanism. The proof of unbounded recursion and universal computation is in Lean. The witness for the universal machine is existential.

For input row 1 the three commands appear at depths 5, 4 and 3 measured from their respective row roots. Only row 1 appears at the common depth 4. The example deliberately checks all three depths so that the limit is visible. [Recorded run](checks/port_demo.log)

## Source and verification

[RecursiveResults.lean](formal/RecursiveResults.lean) imports the earlier guarded results, the new recursive construction and the proof of its limitation. The modules beginning with `Live` contain the core recursive construction. `PaperTheorem` proves the original result. `ReaderCertificate`, `DemandOrbit` and `BranchExact` import the extensions. The formal development uses Lean 4.35.0 and pinned Mathlib dependencies.

- [Verification summary](checks/audit.log) and [source hashes](checks/source-sha256.txt)
- [Build log](checks/source-build.log) and [fresh kernel replay](checks/leanchecker.log)
- [Nanoda check](checks/nanoda.log) and [independently printed theorem statements](checks/nanoda-endpoints.log)

The earlier guarded construction and the recursive one have distinct interfaces. The word theorem concerns deterministic source machines. The binary construction has a separate interface for querying histories. This package makes no claim of external peer review, priority, submission or prize acceptance.
