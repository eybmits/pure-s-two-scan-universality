# How the recursive switch works

## 1. What must be proved

Let a source machine have a finite control, a finite alphabet and a total instruction function. A conventional machine that stops is converted into one with a signal phase and a spent phase. That lets us describe the entire execution as a sequence of configurations including the ones after the answer.

Write $H_i$ for the corresponding heap of two stack descriptors at step $i$. Let $C_i$ be the ground S term encoding a call on those two descriptors. The construction provides a single partial selector $P$ fixed for the whole run. The same selector works for all tables with the same two enumeration sizes. It returns a subtree or fails. The induction needs three properties.

1. If $C_i\to^* t$ and $P(t)=u$, then $C_{i+1}\to^*u$.
2. On each allowed sweep schedule $F$, there exist delays $d,a$ such that for every $k\ge 0$,
   $$P(F^{d+k}C_i)=F^{a+k}C_{i+1}.$$
3. If the selection succeeds at $t$ and $t\to^*t'$, it still succeeds at $t'$ and returns a reduct of its earlier answer.

This is [LateLink](formal/LiveTrace.lean). The second delay matters. The selected subtree can start reducing before a sibling gate indicates that it is ready. Requiring it to remain untouched until the reader sees the signal would introduce a synchronization assumption.

[Live.one_step](formal/LiveNext.lean) proves those properties from the ordinary transition on a heap carrying a valid library. [Live.flow_rep, flow_step and flow_lib](formal/LiveFlow.lean) prove that the transition exists at every step, preserves the library and realizes the source machine's two-stack tape. They supply the induction hypotheses again at step $i+1$.

## 2. What the selector can see

All objects are trees over the single leaf $S$, with ordinary application and the sole contraction

$$ S\,x\,y\,z \longrightarrow (x\,z)(y\,z). $$

The 35-state algebra in [StarlingAlgebra](formal/StarlingAlgebra.lean) evaluates an S tree from the leaves upwards. It satisfies the S equation on all triples. Thus contraction preserves its value. A term with value 34 is called dark. In an application with a dark left child, the root can never become an S redex. Either child can develop independently. The [core lemmas](formal/ShieldCore.lean) prove these facts.

For navigation, keep an application node exactly when its left child is dark. Recursively apply this operation to both children of a kept node. Replace everything else by a single leaf. This defines [prune](formal/LivePassive.lean). The locator's elementary left and right moves work only at kept nodes.

The theorem `same_address` states that if two trees have equal prunings, every successful iterated read in the first has a matching read along a common physical address in the second. The theorem applies even to malformed trees. Normal subtrees prune to a leaf. More directly, `replace_head_marker` and `marker_independence` allow guarded decoder markers to be replaced by arbitrary normal payloads and replay the same contraction addresses. The iterated selections still have equal pruned answers.

This last statement keeps the executable control strips fixed. Those strips carry information about the machine configuration. Changing an active control bit can and should change the future observable tree.

## 3. How a gate passes a continuation

Use $[u,v]=S\,u\,v$. Let $c$ be the fixed guard called `cap`. The two gates in [LiveWire](formal/LiveWire.lean) are

$$G_0=[S,S\,c],\qquad G_1=[S\,c,S\,c].$$

For a normal argument $x$, $G_0\,x$ contracts to $[x,[c,x]]$, which is normal. The designated right move never succeeds. For $G_1$, two forced contractions give

$$G_1\,x\longrightarrow [c,x]\,[c,x]\longrightarrow (c\,[c,x])\,(x\,[c,x]).$$

The left child is dark. The right child contains the actual argument applied to its new environment. Put $x=[K,E]$, with an admissible command $K$ and normal environment $E$. The next protected left move gives the actual call

$$ K\,[c,[K,E]]. $$

Thus the continuation and environment come from the reducing S term. The reader does not construct either one. The formal lemmas are `gate_off`, `gate_on` and `row_link`.

## 4. How lookup avoids decoding the key

Let $N$ be the length of a finite enumeration that covers all tags and $m$ the number of distinct tags. A descriptor with tag $k$ carries executable gates, one per enumeration slot. A gate is on precisely where the slot contains $k$. When an enumeration has duplicates, rows use the first index and the bank contains only distinct rows.

For a row with first index $i$, the compiler inserts $N-i$ copies of a fixed path segment. One more segment hands the row command and its environment to the strip. Reading slot $i$ then needs $i$ segments. The designated distance is therefore the same for every row.

$$ (N-i)+1+i=N+1. $$

At that distance the gate is on exactly when the row matches the current key. [LiveRouter](formal/LiveRouter.lean) proves the path identity, correct transfer for the matching row and failure for every other row under **all** legal reducts. [LiveBank](formal/LiveBank.lean) combines the identical port tests. Although implemented as a left-to-right search, no priority decision between two live designated ports is needed on these inputs.

There are two banks. The first uses the opposite stack descriptor, which carries the machine control. The second uses the focused descriptor, which carries the scanned symbol. The new record and its active strips were compiled into the selected instruction. [Live.dispatch](formal/LiveTable.lean) installs the record, retaining the commands and both older descriptors in its environment.

## 5. How the loop closes

A call applies a cell containing one stored descriptor to a cell containing the other. The first forced steps preserve a copy of the current context on the left and launch the next access on the right. A library stored in the heap supplies the compiled table. The two bank lookups install a descriptor for the write and the updated control. The next call must use that new descriptor together with the correct earlier stack.

The [memory selector](formal/LiveMemory.lean) follows fixed paths enabled by eight structural gates. They govern library access, traversal of older records and the choice among turning, continuing across an empty tail and continuing across a nonempty tail. A turn retains the former opposite stack. Continuing straight requires the focused tail. The empty case uses the library's zero cell. Every traversal that follows an older record descends into a strictly smaller subtree.

The selector still observes these branching signals. It does not decode a numeral for the instruction, look up a transition, rewrite a term or schedule a contraction. Once it reaches the next call, the same invariant applies with the updated heap.

[Live.recursive_orbit](formal/LiveOrbit.lean) composes the time shifts. For each sweep $F$ there are functions $d_i,a_i$ with nondecreasing $d_i$ such that

$$P^i(F^{d_i+k}C_0)=F^{a_i+k}C_i\quad\text{for all }i,k.$$

This quantifies over arbitrarily many machine steps from one seed. Every finite prefix is eventually recoverable simultaneously. Each reported result remains correct under later contractions. The proof covers parallel innermost and parallel outermost rounds, and [Live.fair_prefix](formal/LiveFair.lean) covers paths that repeatedly catch up with complete developments. Soundness requires no fairness. Progress on every possible unfair infinite reduction is outside the result.

## 6. Why the observer is limited

[LiveMachine](formal/LiveMachine.lean) formalizes finite-state selection. Given arbitrary labels from a finite type at subtrees, a selector machine reports the selected descendant's label or failure. Each node uses finite child summaries and the children's labels. It cannot consult the label of the current root. The construction is closed under composition, guarded moves, alternatives and strictly descending loops. For loops, a child summary includes the success or failure of the remaining search. This permits unbounded descent with a finite state set for each fixed selector.

[LiveRegular](formal/LiveRegular.lean) proves this property for the whole successor selector. It also compiles an alarm into a bottom-up tree automaton. The alarm watches fixed positions corresponding to the signal phase on the opposite descriptor's control strip. Its runtime inputs are the tree, two fixed sizes and a fixed list of slot positions. All of these constants are chosen before the program and input are supplied.

The test depends only on the pruned tree. It can recognize that an answer has appeared before decoding a single stored marker. The separate value reader decodes stored stack records. Its candidate scan is bounded by the current tree size because every successor is a proper subtree. The finite automaton claim applies to detecting the signal. Emitting an arbitrary output string also needs the value reader.

[Live.Universal.regular_universality](formal/LiveDomain.lean) combines this detector with a single fixed universal source machine. [Live.Universal.via_clock](formal/LiveUniversal.lean) relates the new simulation to the source clock. The proof reuses the established source universality result through that clock. No old tag-based routing operation is called by the new locator.

## 7. A sharp limitation

A row can have an enabled gate at a different depth. If the current key has first index $j$, then looking in row $i$ at distance

$$ (N-i)+1+j $$

reaches the on gate even when $i\ne j$. The shared port uses distance $N+1$. Only the matching row aligns. The [small executable test](verification/port_demo.py) demonstrates both observations on whole trees.

[Live.Limits.every_entry_physical](formal/LiveLimit.lean) makes the limitation precise for both banks. Starting at the applied table with the current environment, for each pair of row tags and each allowed sweep there exist a time and an address where the corresponding installed candidate is literally present. These times and addresses may differ. The theorem makes no claim that every such candidate is a valid successor.

Consequently, a fixed finite observer can recover the recursive computation without interpreting stored machine tags. A requirement that reduction produce only the correct candidate anywhere in the raw tree would require an additional construction. This particular compiler still performs speculative work.

## 8. Getting a word without decoding the stacks

The first detector can signal before the second reader is ready. The second reader waits for a complete sequence of positive probes. The terminal machine keeps moving right and preserves each cell it passes. Its opposite stack therefore presents the successive output digits. A lit blank ends the answer. A missing probe always means wait. This distinction also handles the empty answer.

[StreamTheorem](formal/StreamTheorem.lean) connects the probes to the answer. [Downward](formal/Downward.lean) and [WordCompiler](formal/WordCompiler.lean) turn the search into finite control. With $L$ leaves there are $2L-1$ nodes to mark, at most $L$ visits on the descending path and at most $L-1$ bits to reverse. [FiniteReader](formal/FiniteReader.lean) counts those operations for an explicit tree with fixed finite tables. The marked tree occupies space. The estimate does not bound the time to reduce the tree or to expand a shared representation.

[ReaderCertificate](formal/ReaderCertificate.lean) combines the linear charge, regular tests, input blocks, deadlines and independence from hidden markers for a single choice of machine and reader. [LiveRegularTarget](formal/LiveRegularTarget.lean) asks the simpler question of reaching one fixed regular set. This already gives a complete computably enumerable language on binary tree codes.

## 9. Where the computation can take place

For $N$ enumerated tags and $m$ distinct tags, [TimeOrbit](formal/TimeOrbit.lean) gives $H(k)=k(13N+2m+96)+30k^2$ rounds to expose tape queries through physical tick $k$. Allow $4N+10$ additional rounds for the alarms. The ticks include the work of the fixed interpreter. [HeadOrder](formal/HeadOrder.lean) proves that a single leftmost-outermost contraction at each step can instead spend forever on the left arm of the seed.

[DemandOrbit](formal/DemandOrbit.lean) gives a separate, focused execution. During each lookup the prescribed path enters one child of a fork and leaves its sibling alone. A rejected probe ends in normal form. Its surrounding row can still have redexes. This explains why the focused strategy and the unrestricted reachability result in Section 7 are compatible.

## 10. Recording choices

In the [binary construction](Branching.md), an address is a word of choices. A cut records the finite prefix-closed set of addresses visible in a tree. From a designated representative of a cut, either missing child of a visible word can be revealed without revealing its sibling. Further reductions preserve every visible tape label. When two histories disagree, the tree can retain both. The theorem concerns the order of such cuts under reachability. It leaves individual reductions free to expose additional histories or to make no visible progress.
