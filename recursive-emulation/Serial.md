# Proof map for serial and branching pure S reduction

[Paper](depth-paper/main.pdf) · [Lean sources](formal/) · [Types of checked statements](checks/endpoint-types.log) · [Verification](verification/REPLAY.md) · [Executable guide](verification/serial/README.md)

## Read the claims in this order

1. [DepthOrder.lean](formal/DepthOrder.lean) defines the deterministic step on all ground S trees. Every successful step is a single ordinary innermost contraction. The only parameter is a period `N+128`. [DepthAddress.lean](formal/DepthAddress.lean) proves that the rule chooses the least of all redex addresses in a fixed total order. A postorder traversal can do this with ordinary root matching alone.
2. [InterpExplicit.lean](formal/InterpExplicit.lean) proves `DepthS.Interpreter.Explicit.universal`. The capacity 162, the writer on `program#input` and the dictionary are fixed before the quantifier over partial computable functions. The result is a value at the first literal mark and at every later snapshot on that order.
3. [DepthExclusive.lean](formal/DepthExclusive.lean) quantifies over every literal occurrence of an applied instruction with normal label and body. Both the exact redex and its next contraction are identified. [DepthSingle.lean](formal/DepthSingle.lean) counts positions, including repeated identical subterms. This is the change from the [parallel construction](paper/main.pdf), where off-position alternatives were possible.
4. [DepthBisim.lean](formal/DepthBisim.lean) defines an edge on observed configurations of a second compiler. The left side of `configuration_graph` uses a seed, alphabet interface, innermost relation and actual observations. The right side uses the source machine. [DepthLimits.lean](formal/DepthLimits.lean) shows why the same single-valued claim for **all** innermost contractions is impossible in general.

## Trace the deterministic proof

| Purpose | Definitions and lemmas |
| --- | --- |
| Finite keys and compiled tree | [DepthCompile](formal/DepthCompile.lean), [DepthCompact](formal/DepthCompact.lean). The compact machine uses two different lists for its two lookups. |
| Select one row | [DepthGates](formal/DepthGates.lean), [DepthBank](formal/DepthBank.lean), [DepthLookup](formal/DepthLookup.lean). The length of the pulse and the number of skipped rows cancel exactly. |
| Construct the next descriptor | [DepthBuild](formal/DepthBuild.lean), [DepthInstall](formal/DepthInstall.lean), [DepthModes](formal/DepthModes.lean), [DepthPaths](formal/DepthPaths.lean), [DepthTape](formal/DepthTape.lean). |
| Every intermediate term | [DepthRoute](formal/DepthRoute.lean) and [DepthOrbit](formal/DepthOrbit.lean). The surrounding syntactic context is retained. The scan lists every pending command and every committed receipt. |
| Observe the prefix syntax | [DepthWord](formal/DepthWord.lean), [DepthWindow](formal/DepthWindow.lean), [DepthParser](formal/DepthParser.lean). Every bit offset is tested, even offsets inside the compiled libraries. |
| One-way finite-state interfaces | [DepthTransducer](formal/DepthTransducer.lean) proves equality on all binary strings. [DepthOneWay](formal/DepthOneWay.lean) reads `input#program` left to right and outputs a tree in prefix syntax. To remove both reversals from the interfaces, the simulated program computes the reversed value on the reversed input. |
| Universal computation | [DepthInput](formal/DepthInput.lean), [DepthOutput](formal/DepthOutput.lean) and [StreamTheorem](formal/StreamTheorem.lean). The earlier finite-machine output theorem is reused. |
| Halting and enumerability | [DepthHalting](formal/DepthHalting.lean) for an arbitrary partial table or TM0 machine. [DepthComplete](formal/DepthComplete.lean) for a fixed order and a fixed ten-bit literal, including the treatment of invalid input words. |
| Cost and sharing | [DepthBounds](formal/DepthBounds.lean), [DepthSpace](formal/DepthSpace.lean), [DepthCompressed](formal/DepthCompressed.lean). The gaps between events grow. Full expansion is exponentially large at the calls. |
| Same scheduler with a different edit | [DepthChooser](formal/DepthChooser.lean), [DepthControl](formal/DepthControl.lean). Replacing a selected redex by two copies keeps the choice algorithm identical. Every regular eventual query for that edit has a uniformly bounded witness. [DepthSplit](formal/DepthSplit.lean) treats a separate class of leaf replacements. |

The parameterized construction above gives [DepthS.universality](formal/DepthUniversal.lean) and [DepthS.SerialIO.one_way](formal/DepthOneWay.lean) with `input#program` in that order. The following numerical version places the program first.

## One explicit interpreter

| Step | Evidence |
| --- | --- |
| Fix the physical system | [InterpTable](formal/InterpTable.lean) has forty states and twenty symbols. [InterpStack](formal/InterpStack.lean), [InterpReturn](formal/InterpReturn.lean) and [InterpSelect](formal/InterpSelect.lean) implement a stack operation and choose the transfer using its result. |
| Compile a binary tape guest | [InterpSimulate](formal/InterpSimulate.lean) and [InterpSerial](formal/InterpSerial.lean) prove both directions of halting and the final left stack, nearest bit first. |
| Compile arbitrary finite source alphabets | [InterpFull](formal/InterpFull.lean) and [InterpFixed](formal/InterpFixed.lean) give the word theorem with a one-state writer. The choice of universal source determines a fixed preamble. |
| Inspect one contraction | [DepthLocal](formal/DepthLocal.lean) samples the first 23 bits of the selected redex. The resulting token sequence equals the entire snapshot reading at every time. [InterpOnline](formal/InterpOnline.lean) gives an equivalent five-state reader and the fixed prefix `1110110101000` for stop. |
| Assemble a stack listing | [InterpRun](formal/InterpRun.lean) proves that a successful bounded stack computation gives the forward result after reversal. [InterpComplement](formal/InterpComplement.lean) instantiates the result with a 309-bit program on all binary words. Its output has at most one bit, so reversal has no effect. |
| Specify every constant | [InterpLoader](formal/InterpLoader.lean) and [InterpExplicit](formal/InterpExplicit.lean) move the preamble into a binary program. A 21-state writer reads `program#input`. The program can depend on the source machine. No choice of machine remains in the writer, reduction order or decoder. The decoder takes the data bits in forward order. |
| Detect halting | [InterpIndex](formal/InterpIndex.lean) proves completeness at period 290, including a unary input family. [InterpHaltPost](formal/InterpHaltPost.lean) and [InterpHaltWord](formal/InterpHaltWord.lean) give the 38-state case with period 282. |
| Change the dynamics | [InterpCompare](formal/InterpCompare.lean) gives all computably enumerable languages via the marker. With the same encoding, switching to leftmost-outermost or to copying yields regular input languages even for arbitrary properties of a full finite-state trace. |

## What changes under leftmost-outermost reduction

The [ordinary root, left, right strategy](formal/HeadOrder.lean) has a different outcome for these same unframed seeds. [DepthSpine](formal/DepthSpine.lean) and [DepthHead](formal/DepthHead.lean) give one symbolic trajectory over seven parameters. [DepthOutermost](formal/DepthOutermost.lean) proves that every step exists and the entire token scan is always empty.

The stronger [trace theorem](formal/DepthHeadRegular.lean) applies to any fixed finite bottom-up observer. Its initial states on the seven parameters determine its entire infinite trace. Any property of that trace therefore agrees on this family with a regular predicate on the initial tree. First hits have [a uniform bound](formal/DepthHeadBound.lean) for each fixed test. The proof does not compute a bound from an arbitrary test.

[DepthOrderGap](formal/DepthOrderGap.lean) gives one primitive recursive family indexed by programs. With the periodic order the ten-bit marker occurs exactly on halting programs. With the other order even changing the regular test cannot recover this undecidable event on that family. The [example check](verification/serial/test_outermost.py) compares the first 512 selected depths on four seeds. Other choices of seed lie outside the negative theorem.

## Three observations of nondeterminism

All use a total binary write-and-move table. The choice at a fork is an allowed S contraction. A machine presenting a terminal action can be totalized with a marked continuing state. A terminal machine state need not be an S normal form.

**Interleaving.** [DepthRace](formal/DepthRace.lean) allows either busy child at phase one. [DepthGraph](formal/DepthGraph.lean) and [DepthObservation](formal/DepthObservation.lean) give the exact finite prefix-closed sets of visible histories. Each allowed missing edge can be added by itself from each reachable representative. [DepthFinite](formal/DepthFinite.lean) gives regular path and label queries. [DepthBranches](formal/DepthBranches.lean) covers infinite executions, including unfair ones.

**One history.** [DepthLine](formal/DepthLine.lean) prefers a child with a proper descendant redex at the same tie. [DepthCompare](formal/DepthCompare.lean) and [DepthEquivalence](formal/DepthEquivalence.lean) identify exactly the steps preserving a single chain. [DepthEveryPath](formal/DepthEveryPath.lean) and [DepthLineOutput](formal/DepthLineOutput.lean) give the infinite paths and the literal transcript. [DepthLocated](formal/DepthLocated.lean) recovers each pre-action tape.

**One ordinary configuration.** This variant uses extended labels and a passive initial field. [DepthNotice](formal/DepthNotice.lean) and [DepthScreen](formal/DepthScreen.lean) give the reader. [DepthProject](formal/DepthProject.lean) proves current tape recovery. [DepthQuotient](formal/DepthQuotient.lean) identifies equal oriented tapes. [DepthCanonical](formal/DepthCanonical.lean) forgets orientation and unused blank suffixes. [DepthBisim](formal/DepthBisim.lean) proves the exact reachable labelled graph, availability from each representative and both directions for infinite executions. Distinct S terms can represent the same vertex. The graph result does not use a raw ten-bit marker as a complete tape decoder.

## Boundaries

The serial theorem concerns one specified order. The line and interleaving theorems use two specified subrelations. The obstruction for all contractions assumes a live single-valued display and two source states with disjoint futures.

The [unrestricted theorem](Branching.md) in Sections 32–38 uses a separate compiler and a reader returning a labelled tree. The [exact trace result](formal/DepthRawSpectrum.lean) preserves a whole sequence of pictures at strictly increasing checkpoints. The [event graph](formal/DepthRawUniform.lean) is exact whether all new edges or only isolated additions are counted. Arbitrary S reductions can stall invisibly forever. From every reachable term both [silent and fair continuations](formal/DepthRawFair.lean) exist.

The [tests](verification/serial/tests.log) concern finite examples. [CheckSeeds](verification/serial/CheckSeeds.lean) compares twelve individual compiler outputs, all 1,560 table entries and 415 initial physical tapes with Lean. It also checks the exact 309 program bits and the entire one-state example after 278 contractions. [DepthCache](formal/DepthCache.lean) verifies the Lean evaluator used for that comparison. [InterpShared](formal/InterpShared.lean) verifies the shared-library comparison with the literal seed specification. The interpreter semantics are proved in Lean. Equivalence of the Python, C++ and Wolfram Language implementations for every input is unproved. The formal theorem, runnable examples and prize adjudication are separate matters.
