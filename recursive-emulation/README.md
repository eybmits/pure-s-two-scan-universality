# Universal computation by pure S reduction with a regular detector

[Read the paper](paper/main.pdf) · [Inspect the main theorem](formal/PaperTheorem.lean) · [Review the verification log](checks/audit.log)

## Reading guide

Start with the three rows in Figure 1 on page 6. The open gate in each row is at a different depth. Only one opens at the common probe. Sections 7–11 turn that idea into a computation that can repeat indefinitely. Sections 12–15 construct the observer and prove the input/output theorem. Proposition 12 on page 16 explains precisely what can happen away from the probed positions.

Appendix A prints the statement directly from the Lean source. The file [PaperTheorem.lean](formal/PaperTheorem.lean) includes the complete proof of `Paper.main`. Use the section references in the paper to find each intermediate lemma. The earlier guarded and multiway results enter through the same Lean project and retain their own observation rules.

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

**The scope matters.** A wrong row cannot report an answer at its designated port. Other positions in the raw tree can still contain that row's candidate. This package proves both statements. The stronger requirement that only one candidate ever be built anywhere remains open.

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

## Run the small example

From this directory, run `python3 verification/port_demo.py` with standard Python 3.10 or later. This exercises the three-row routing mechanism with a minimal environment. It uses just S and application and contracts the whole tree under both parallel schedules. The six cases are a diagnostic for the gate mechanism. The proof of unbounded recursion and universal computation is in Lean. The witness for the universal machine is existential.

For input row 1 the three commands appear at depths 5, 4 and 3 measured from their respective row roots. Only row 1 appears at the common depth 4. The example deliberately checks all three depths so that the limit is visible. [Recorded run](checks/port_demo.log)

## Source and verification

[RecursiveResults.lean](formal/RecursiveResults.lean) imports the earlier guarded results, the new recursive construction and the proof of its limitation. The recursive construction is in the modules beginning with `Live`. The main theorem is in `PaperTheorem`. The formal development uses Lean 4.35.0 and pinned Mathlib dependencies.

- [Verification summary](checks/audit.log) and [source hashes](checks/source-sha256.txt)
- [Build log](checks/source-build.log) and [fresh kernel replay](checks/leanchecker.log)
- [Nanoda check](checks/nanoda.log) and [independently printed theorem statements](checks/nanoda-endpoints.log)

The earlier guarded construction and the recursive one have distinct interfaces. The new recursion theorem concerns deterministic source machines. The older multiway results still use their original reader. This package makes no claim of external peer review, priority, submission or prize acceptance.
