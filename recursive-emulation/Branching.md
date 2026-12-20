# Unrestricted S contractions and a simultaneous reader

## Deterministic machines

[OneRoute.joint](formal/BranchHistory.lean) puts two observations on the same unrestricted seed. Duplicate the machine instruction on both branches. All visible configurations at depth i are the deterministic configuration at time i, for every reduct. Following the all-zero arm gives an actual displayed tape and a nondecreasing clock, with the exact prefix up to that clock. From every reduct, every development-fair continuation and repeated complete developments eventually show each finite prefix permanently. [A second reader](formal/BranchUniversal.lean) recovers the answer with finite labels and one descending path. Its charge is at most four times the leaf count minus two. This cost refers only to the answer reader.

[Deterministic.all_orders](formal/DepthRawDeterministic.lean) proves the deepest-visible version for the finite-dimension wrapper. Neither progress theorem covers arbitrary starvation. On the [standard parallel encoding](Standard.md), the stronger schedule-independent threshold counts maximal disjoint rounds.

## Nondeterministic machines

[Sections 32–38 of the paper](depth-paper/main.pdf) use a different compiler from the periodic serial construction. Start with a total write-and-move machine with two actions per state and symbol. Both actions may do the same thing. Use states `0,…,q`, symbols `0,…,k` and blank `0`. Write `y(w)` for the ordinary configuration after following the bits of a word `w`. A picture is a finite rooted binary tree whose node at `w` is labelled `y(w)`.

**The reader gets one untyped S term.** The seed stores the two dimensions in a passive unary header. [DepthRawFrame](formal/DepthRawFrame.lean) defines `Live.Branch.Raw.Uniform.decode`. It returns an entire image without a word argument. The route to each child is determined by the protected forks, before reading state or tape markers. The transition table is in the seed. [DepthRawFair](formal/DepthRawFair.lean) proves that a displayed label is read from an actual subterm reached by reduction of that machine call.

| Result with all redexes available | Lean source in `Live.Branch.Raw.Uniform` |
| --- | --- |
| The images of all reducts are exactly the pictures. Every step preserves every previous vertex and label. | [`exact_images`, `inclusion`](formal/DepthRawSpectrum.lean) |
| The sequences that occur at strictly increasing times are exactly the increasing sequences of pictures, repetitions allowed. The same sequences are possible on paths adding at most one word per step. | [`exact_traces`](formal/DepthRawSpectrum.lean) |
| Every actual path has a replay from the same seed, preserving its entire sequence of images at strictly increasing checkpoints and adding at most one word per step. | [`serialize`](formal/DepthRawAll.lean) |
| Unions over infinite paths give all nonempty prefix-closed sets, even finite ones. | [`all_trees`](formal/DepthRawAll.lean) |
| Each prescribed infinite choice stream lifts along one physical path, with each new edge on a single contraction. | [`lift_path`](formal/DepthRawUniform.lean) |
| Both permanent silence and a development-fair continuation are available from every reduct. All fair continuations eventually show each finite word permanently. | [`freeze`, `fair_exists`, `exhaustive`](formal/DepthRawFair.lean) |
| From any reduct every missing word has a subsequent first crossing. The graph of new edges is exactly the reachable machine graph. Restricting the count to single additions gives the same graph. | [`downstream`, `graph`](formal/DepthRawUniform.lean) |

## Retaining just one history

[Sections 39–42](depth-paper/main.pdf#page=39) cover the effect of merging reductions. Three requirements for a reader of the current term are coverage of every reachable machine configuration, a possible future read from every reachable term, and reachability of later reports from earlier ones. No bound on silent delay is imposed.

* [Directed.criterion](formal/DepthRawDirected.lean) gives the exact condition for these requirements. Every two reachable configurations must have a common future. The constructed selector may return a state outside the current picture.
* [Visible.criterion](formal/DepthRawVisible.lean) treats a total, path-sound selector that reports a visible configuration and agrees with the tip on chains of the unrestricted compiler. The reachable configurations must be pairwise comparable by reachability. Both criteria are existence statements. Their selectors use classical choice and may depend on the machine and input.
* [Boundary.streams and Boundary.unavoidable](formal/DepthRawBoundary.lean) describe the tradeoff if liveness is dropped. A fixed reader returns the tip on chains and goes permanently silent on a fork. Every prescribed stream has a path on which it is always defined. Every development-fair path eventually enters permanent silence.
* [Memory.common_memory and Memory.unrestricted](formal/DepthMemory.lean) permit extra memory. For one machine with one state and three symbols, covering all n-bit choices forces at least 2^n distinguishable memory values at a common future term. No finite amount suffices even for that one machine.

The [causal construction](formal/DepthCausal.lean) stores just the word of choices. It uses two independent [clock terms](formal/DepthRawClocks.lean). A contraction in the last clock tests a bit determined by comparing the other two components' sizes. The bit is appended only if the corresponding child is present. Every reachable pair of term and memory admits both next choices, and the reported label always comes from a visible address. A [fair realization](formal/DepthCausalFair.lean) exists for every stream. Every development-fair path progresses without bound. Unfair schedules may stall.

The space statement counts bits retained between steps. Reading a tree may require additional working storage. The simultaneous reader and the partial chain reader can start over from the current term at every observation.

## Reproduce one ordinary path

Run `python3 -B verification/branch_demo.py` from the directory containing this guide. The [example](verification/branch_demo.py) fixes the two alphabet sizes at two and uses the two action tables at the top of the file. The [log](checks/branch_demo.log) gives the seed digest and the seven crossings. The input is `10` with the head on the first bit and a blank of zero.

The schedule requests `1`, `0`, `10`, `11`, `01`, `00`, `101` in that order. It may inspect protected routes to decide where to spend work. This witnesses one path under the unrestricted relation. Each edit is an ordinary single-occurrence S rewrite. A slot stores a local occurrence under a protected fork. Independently allocated slots prevent an edit from changing another occurrence of a shared subtree. The check compares the immutable trees on the two sides of each crossing and verifies the unchanged sibling along the entire changed address.

The image reader starts from the root with zero pending rounds. It has no history argument and scans both branches. All displayed states, tape heads and tape sides are compared with an ordinary dictionary-based machine simulation after the snapshots are taken. At history `10` the initial configuration recurs. The simulation also verifies that `101` and `1` have equal labels. This is a finite executable check. The Lean proof applies to arbitrary finite dimensions and paths.

## What counts as a machine edge

For one ordinary contraction from `t` to `u`, take all histories `wb` displayed in `u` and absent in `t`. Record the edge with bit `b` from the label at `w` to the label at `wb`. Both can be read in `u`. In the singleton version the parent must already be readable in `t` and `wb` must be the only addition. These predicates have no machine transition function as an argument. Equal configurations are identified after reading the histories. This preserves merges and self-loops.

The proof of completeness uses chosen representatives. From an arbitrary reduct the first appearance of a requested word can coincide with other appearances. The theorem does not assert isolated extension from every arbitrary reduct, exclusive execution of one instruction on raw paths or an isomorphism of the two unobserved graphs. [Confluence](formal/DepthLimits.lean) rules out a live single-valued display of machines with disjoint futures under unrestricted reduction.

## Reader budget

[DepthRawRead](formal/DepthRawRead.lean) proves disjoint descent into the two children. There are at most `B` displayed vertices for `B` S leaves. [DepthRawQuery](formal/DepthRawQuery.lean), [DepthRawPorts](formal/DepthRawPorts.lean) and [DepthRawCost](formal/DepthRawCost.lean) implement both routes in a bounded navigation language. [DepthRawTape](formal/DepthRawTape.lean) validates marker lookup by length and proves the two stack bounds. The [executable metered reader](formal/DepthRawBudget.lean) agrees with the original on every input, including malformed ones. The count covers navigation instructions on the size- and colour-annotated tree and reserved descriptor lookups. Its upper bound has degree five in `B` and is quadratic for fixed dimensions. This concerns a single snapshot. Expanded terms can grow very rapidly.

## The underlying guarded construction

Let each pair of control state and scanned symbol have two labelled instructions, indexed by a bit. Both instructions are total. Their effects may coincide. A finite cut is a finite nonempty prefix-closed set of bit strings. The empty string is the root.

**Theorem.** From one S seed for the table and initial tape, every reduct displays a finite cut of correctly labelled configurations. The label at a visible word is the tape obtained by performing that word of actions. It is read from a physical call in the current tree. Visibility and labels persist under all subsequent contractions. Every requested finite family becomes visible together on each admissible sweep and on each development-fair path. From any reduct one can reach a tree displaying any specified finite family, possibly together with more histories.

There is also a choice of one reachable representative for each cut, such that one representative reaches another exactly when their cuts are ordered by inclusion. From such a representative, either child of any visible word can be added **alone**. The resulting tree is again a representative. Every intermediate reduct between the two shows either the old cut or the new one. Every reachable tree has the same observed cut and labels as a representative. This last assertion is observational equality, with no requirement that the representative be reachable from that tree.

**Construction.** Replace the final command in each row by the S pair of the two commands. The same row is selected by the two original switches. A single contraction of the selected pair applied to its boxed environment produces two command applications with copies of that environment. Their fork is protected. Each command then installs its own head and proceeds via the original memory continuation. Crucially, the stored command wrapper contains the *pair*, so the same descriptor convention works recursively for both branches.

The one-edge selector uses only the requested bit and the two public interface dimensions. It has a finite annotation machine. For a fixed word, visibility is regular. Selection of physical addresses factors through the pruned tree, before tape or control markers are decoded. Decoding the chosen tape uses the alphabet interface. No transition table is supplied to the reader.

**Proof of isolation.** A socket from A to B is a context K such that A reduces to K[B], reductions lift through K, and the selector on K[V] returns V whenever B reduces to V. Socket contexts compose. The key step is the memory gate. Reduce only the left-hand lamp until its positive signal appears, and leave the right-hand payload fresh. This provides a socket even where synchronous observation would already give an aged payload. Blocked earlier rows cannot interfere. The two fresh command arms have no completed installation yet, so each child can remain invisible while its sibling runs. Recursively insert the contexts for the desired nodes only. Choosing these contexts consistently gives the representatives. Inclusion gives reachability by lifting inside the two independent arms, and persistence yields the converse. An intermediate cut between a cut and its one-word extension has only those two possibilities.

This proves an order embedding of cuts and exact reachability of labelled successors for total binary tables. It does not identify a reduct with a unique branch, require isolated extension from every arbitrary reduct, rule out off-port candidates, or assert graph isomorphism of individual contractions with machine steps.

The Lean files are BranchLive, BranchGraph, BranchPlug, BranchMemory, BranchCuts and BranchExact. The main declarations in Live.Branch are simple, walk_tracks, regular, visibility_prune, physical, edge, sweep_family, fair_family, exact_cuts and local_extension.
