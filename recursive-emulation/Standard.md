# How to review the deterministic result

[Read the paper](referee/main.pdf) · [Inspect the specification](formal/StandardSpec.lean) · [See the proof](formal/StandardCorollaries.lean) · [Replay](verification/REPLAY.md)

## Read one statement first

[StandardSpec.lean](formal/StandardSpec.lean) imports two Mathlib modules. Its last definition, `StandardS.Result`, fixes all the quantifiers for Theorem 1. Treat the other local files as a proposed proof of this statement. Their definitions are absent from its specification. Lean and the export checker verify the derivation. A reviewer still has to decide whether the definitions express the intended notion of computation.

1. Inspect `Term`, `Step`, `fire`, `normal`, `inner` and `outer`. Every node is S or application. One contraction is possible at the root and in either context. `inner` fires only when both operands are normal. `outer` takes the root first. Otherwise both descend into both operands.
2. Inspect `Reader.visit`. `Fin q` labels and `Fin i` control states give finite tables. The command can fail, stop or move into one child with an optional bit. `Result` uses `emit`, which returns those bits in order. The auxiliary reversed reader `read` connects the earlier compiler to this interface. Cache the bottom-up marks and test the regular domain before emitting to a stream.
3. In `Graph`, membership of a word in the partial value is equivalent to seeing that word on some parallel-innermost iterate. The empty word is a successful output. Failure has its own value `none`. For arbitrary fixed tables, [the converse](formal/StandardConverse.lean) parses, iterates, reads and searches for first success by partial recursion.
4. `Robust` constrains **every** reduct, including any reduct off the chosen path. A result cannot be wrong or later disappear. The last clause states development fairness explicitly. For each snapshot, a later one must also be reachable from its complete development.
5. In `Round`, the constructor `both` can skip a root redex only when some descendant is reducible. Choices on equal subtrees may differ. `Through` counts only complete rounds. `Uniform` quantifies over all such histories after choosing one bound for a defined input.
6. Only the constant suffix depends on the function. The tree is unique given its prefix code. Neither a per-input program nor a function-specific reader appears in the statement.

```sh
lake build +StandardCorollaries +StandardFair +SerialBridge
lake env lean verification/Review.lean
```

[Review.lean](verification/Review.lean) is a short entry point for inspecting the theorem types and axiom lists. The [full replay](verification/REPLAY.md) checks the selected endpoints and their dependencies.

## Why the order can vary

[StandardDynamic.lean](formal/StandardDynamic.lean) uses a comparison sweep. It takes unique steps, descends under permanently protected forks and otherwise idles. A maximal disjoint round from any descendant of a term ends in a descendant of that term's comparison sweep. At a protected fork this follows in each child. At a unique step the earlier reductions have already performed the step or the maximal round must take it. Iterating this argument transfers the time of success on one fixed sweep to every counted history.

For arbitrary individual contractions, [StandardFairSpec.lean](formal/StandardFairSpec.lean) asks that an innermost redex cannot stay unchanged forever at one address. Even a contraction above the address can discharge this condition. [StandardS.fair_progress](formal/StandardFair.lean) proves that each sufficiently late snapshot then admits a derivation containing any prescribed finite number of rounds. This is a sufficient condition. It does not identify a unique standard notion of fairness.

## Which construction proves which claim?

| Property | Where to check |
| --- | --- |
| Standard parallel orders, a fixed finite tree reader, no final reversal | [Theorem 1](referee/main.pdf#page=2), [StandardS.verified](formal/StandardCorollaries.lean) |
| The underlying finite source and physical tape updates | [Parallel construction](paper/main.pdf), [reader proof](formal/LinearUniversality.lean) |
| Every configuration along one fixed arm of the unrestricted deterministic seed and bounded final-answer reader | [BranchHistory](formal/BranchHistory.lean), [BranchUniversal](formal/BranchUniversal.lean) |
| Literal ten-bit test in the serial order, 21-state prefix writer | [Independent specification](formal/SerialSpec.lean), [bridge](formal/SerialBridge.lean) |
| Passive growth for any finite address order, regular eligibility and template retaining a copy | [Passive](formal/Passive.lean), particularly `orbit`, `bounded`, `regular` and `separation` |
| Two-copy serial variant with arbitrary preference at depth 1 modulo 290 | [Universal theorem](formal/FlexibleUniversal.lean), [distinct periodic trajectories](formal/FlexiblePeriodic.lean), [identical observations at every step](formal/FlexibleTiming.lean) |
| Limits for single-valued branching with incompatible futures | [Confluence argument](formal/DepthLimits.lean), [branching guide](Branching.md) |
| Pushdown versus regular observers under leftmost outermost | [Separation guide](Leftmost.md) |

The two-copy serial variant leaves the other 289 priority phases fixed and deliberately retains dormant commands. The single-copy exclusivity theorem does not transfer to it. The parallel theorem allows calls outside its interface. A finite tree automaton can require an unbounded parse stack on flat prefix words. Neither the parallel reader's complete universal tables nor an explicit universal evaluator for the parallel theorem are tabulated by the existence proof.

## Rebuild the short paper

```sh
cd referee
latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error main.tex
```

The [Wolfram Language demonstration](verification/wolfram/README.md) implements the worked example on page 4. [Paths.wls](verification/serial/Paths.wls) tests a complete two-state serial program on two inputs. The examples can be checked without trusting a simulation as evidence for the general theorem.
