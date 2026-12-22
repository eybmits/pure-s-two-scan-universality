# The S combinator is computation universal

**Markus Baumann** · **[Read the paper](universality/S_combinator_universal.pdf)** · [Guide to this version](universality/README.md) · [Statements in Lean](recursive-emulation/formal/MainSpec.lean) · [Certificate](universality/lean/certificate.log)

The combinator S has one reduction rule, `S x y z → x z (y z)`. The paper proves that S alone is computation universal, which answers the question that Stephen Wolfram asked in 2021. In this construction nothing around S can be doing the computing. The encoder replaces letters by fixed blocks, the order is standard parallel reduction without a controller, and one finite automaton, which is fixed before the instructions of the simulated machine are known, reads the results of all computations. All results of Section 2 are verified in Lean 4.

Start with [universality/README.md](universality/README.md). Everything below this line describes the earlier versions, which are kept unchanged.

---

## Earlier version: Pure S computation under standard parallel reduction

**Markus Baumann** · [Read the paper](recursive-emulation/referee/main.pdf) · [Inspect the Lean specification](recursive-emulation/formal/StandardSpec.lean) · [Download the three-paper package](recursive-emulation/Pure_S_Universality_with_Lean.zip) · [GitHub checks](https://github.com/eybmits/pure-s-two-scan-universality/actions/workflows/proof.yml)

Can a tree built from one combinator compute a word while it keeps growing? The only rewrite rule is

$$
S\,a\,b\,x \longrightarrow (a\,x)(b\,x).
$$

[Theorem 1](recursive-emulation/referee/main.pdf#page=2) characterizes the partial recursive functions on binary words by **parallel innermost reduction**. A fixed writer substitutes a block for each input bit. Only a constant suffix depends on the function. A fixed finite tree automaton detects completion, and finite control follows one descending path to emit the answer in order.

- **Safety.** Under any sequence of ordinary S contractions, every reported answer is correct and remains visible forever.
- **Progress.** For each defined computation, one bound on the number of maximal disjoint rounds works across all choices, even with finite extra contractions between rounds. This covers parallel innermost, parallel outermost and repeated complete developments.
- **Individual steps.** A [sufficient fairness condition](recursive-emulation/formal/StandardFairSpec.lean) rules out leaving an innermost redex unchanged at the same address forever. An unfair path can starve the computation.

## Read the proofs

| Paper | What to look for | Lean and examples |
| --- | --- | --- |
| [Main theorem · 10 pages](recursive-emulation/referee/main.pdf) | Exact characterization and progress under changing orders | [Proof guide](recursive-emulation/Standard.md) · [Theorem](recursive-emulation/formal/StandardCorollaries.lean) |
| [Parallel construction · 29 pages](recursive-emulation/paper/main.pdf) | Gates, tape records and a finite tree reader | [Construction](recursive-emulation/Proof.md) · [Worked example](recursive-emulation/verification/LIVE_DEMO.md) |
| [Serial reduction and branching · 54 pages](recursive-emulation/depth-paper/main.pdf) | Exclusive execution, a ten-bit detector and branching histories | [Serial proof](recursive-emulation/Serial.md) · [Branching proof](recursive-emulation/Branching.md) |

The ten-bit detector uses a separate serial order. Under conventional single-step leftmost-outermost reduction, [the companion separates pushdown and regular observers](recursive-emulation/Leftmost.md). Universality with a regular detector under that order remains open here.

## Run an example

From the repository root, use Python 3.10 or later.

~~~sh
python3 -B recursive-emulation/verification/port_demo.py
python3 -B recursive-emulation/verification/live_demo.py 110
~~~

The first command checks the three-row example on page 4 under both parallel orders. The second increments 3 to 4. With the least significant bit first, both orders take `110` to `0010`. The [parallel](recursive-emulation/verification/wolfram/README.md) and [serial](recursive-emulation/verification/serial/README.md#wolfram-language) Wolfram Language examples were tested in Mathics3.

## Verify the current proof

The current Lean project is **[`recursive-emulation/`](recursive-emulation/)**. From the repository root, with the [pinned tools and dependencies](recursive-emulation/verification/REPLAY.md) installed, run

~~~sh
shasum -a 256 -c SHA256SUMS
cd recursive-emulation
lake --reconfigure build
lake env lean verification/Review.lean
~~~

For the full kernel and Nanoda replay, run `python3 verify.py` from that same directory. The [verification record](recursive-emulation/checks/audit.log) covers 340 local Lean modules, 653 selected statements and 18,103 exported declarations.

## Earlier work

The three-paper package above contains the current project. Two earlier releases have separate archives.

- [Direct emulation](direct-emulation/Direct_S_Emulation.pdf) · [Proof archive](direct-emulation/Direct_S_Emulation_Proof.zip)
- [Two-scan universality](submission/Pure_S_Universality.pdf) · [Reproduction guide and Mathlib cache command](TWO_SCAN.md#reproduce-the-result) · [Archive](submission/Pure_S_Universality_v1.2.0.zip)

The root-level `formal/`, `lakefile.lean` and `verify.py` belong to the two-scan project. See the [detailed results and examples](RESULTS.md) for the differences between constructions.
