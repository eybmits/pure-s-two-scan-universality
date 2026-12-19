# How many sweeps expose a computation?

The paper gives the bound $H(k)=k(13n+2m+96)+30k^2$ proved in [TimeOrbit](../formal/TimeOrbit.lean) and its imports. This supplement derives a sharper bound $B$ by hand for the same construction. The sharper formula and claims about the first visible round are separate from the Lean certificate.

## Result

Let $n$ be the length of the enumerated tag list and $m$ its length after deduplication, so $1\le m\le n$. Let $h$ be the maximum of the two initial stack lengths. Start from any [`Live.input`](../formal/LiveNext.lean) for a total finite instruction function. A tick means one [`Live.tick`](../formal/LiveFlow.lean), including a tick after the source has signalled an answer if the machine has been extended to run forever.

**Theorem.** For every [`Shield.Sweep`](../formal/ShieldSweep.lean), after

$$
B(k)=k(13n+2m+61)+7k(k-1)
$$

sweeps plus **eight** more, the same tree answers every [`Live.query`](../formal/LiveOrbit.lean) from tick $0$ through tick $k$, permanently. After $B(k)+4n+10$ sweeps all the corresponding [opposite-tag alarms](../formal/LiveAlarm.lean) are also permanently visible. These bounds hold uniformly in $h$. In particular both parallel innermost and parallel outermost reduction satisfy them.

In fact the first visible round of each query and alarm is independent of the chosen sweep. The first round for query $k$ is at least

$$
k(13n+55)+3k(k-1).
$$

Thus this particular locator takes quadratic parallel time in the number of ticks for a fixed alphabet. The increasing cost comes partly from revisiting the library through all previously allocated records. These are counts of sweeps on the compiled seed. They do not measure the total number of contractions, memory, time to compile, sequential readout time, or the number of internal ticks needed by a universal machine to simulate a guest. Arbitrary development-fair paths can stutter and carry no such round bound.

## 1. Count the age of the selected subtree

Write $F$ for the sweep and $F^t a$ for the term at round $t$ from $a$. A selector from $a$ to $b$ has **displacement** $d$ and **lag** $e$ when it gives no result before round $d+e$ and, for every $t\ge d+e$, gives exactly $F^{t-d}b$. Thus the child is already $e$ sweeps old when first exposed. This refines the existential transfer law in [`Live.LateLink`](../formal/LiveTrace.lean).

A chain of such selectors with parameters $(d_i,e_i)$ has

$$
D=\sum_i d_i,\qquad
E=\max\left(\{0\}\cup\left\{e_i-\sum_{j>i} d_j\right\}_i\right).
$$

Indeed the $i$th selector is reached at local time $t-\sum_{j<i}d_j$. It must have time at least $d_i+e_i$. Taking all those inequalities together gives $t\ge D+E$, and at that time or later the returned term has age $t-D$. This accounts for work done in a payload while its sibling lamp is still opening. Adding all lamp waits would overcharge the path.

The only timing axioms needed are `Sweep.only` and `Sweep.both`. A term with a unique possible one-step result must advance to that result in one sweep. At a protected application, where the left child has color 34, both children advance in every sweep. Color 34 persists, so this holds for all subsequent sweeps by [`Sweep.on_dark`](../formal/ShieldPath.lean#L52). The selector [`Live.step`](../formal/LiveBase.lean) cannot descend until that left child has color 34.

The [forced reductions](../formal/ShieldPath.lean#L146) specify one unique contraction for each `Forced.more` and prove that the pre-contraction root is cold, meaning that its left child is not dark. Counting these constructors gives the following exact displacements. Each listed action ends with a protected projection and has zero lag.

| Action in the construction | Sweeps | Justification |
|---|---:|---|
| A pair applied to an argument, then left or right projection | 1 | `force_pair` |
| A cell, including an open gate | 2 | `force_cell` |
| A feed | 2 | `force_feed` |
| A maker | 4 | `force_maker`, including the two contractions in its left operand |

The normal-argument and protected-child hypotheses are those verified for each composition in [`LiveWire`](../formal/LiveWire.lean), [`LiveDispatch`](../formal/LiveDispatch.lean) and [`LiveMemory`](../formal/LiveMemory.lean). A wire uses one pair per edge. A closed gate cannot give the required projection at any time by `gate_off`. This last assertion concerns its designated port only.

## 2. Time for the two table lookups

A [bank](../formal/LiveBank.lean) has $m$ rows. A tag has a zero-based rank $r$ in the deduplicated bank and a first index $j$ in the original list. These indices can differ. The successful row requires $r$ right projections and one left projection. Every earlier or later wrong row is blocked at the common port on **all** reducts by [`row_block`](../formal/LiveRouter.lean). Thus before the successful row opens, no alternative can succeed. Reading failed alternatives takes no S sweeps.

Put $w=1+|\mathrm{seg}|$. The [segment definitions](../formal/LiveStore.lean) give $w=4$ for the opposite bank V and $w=9$ for the focus bank U.

| Part of one lookup | Displacement |
|---|---:|
| Reach the row | $r+1$ |
| Padding wire | $w(n-j)$ |
| Applied cell and the projections of `presentV` or `presentU` | $2+(w-1)$ |
| Advance along the gate strip | $wj$ |
| `jack`, namely left then right | $2$ |
| Open gate | $2$ |
| Project the command | $1$ |

In `presentV` there are three pair projections after the cell. In `presentU` there are eight. The $j$ terms cancel, leaving $w(n+1)+r+7$ sweeps. [Installation](../formal/LiveDispatch.lean) then uses two feeds, one maker and one pair, for $2+2+4+1=9$ sweeps. If the focus and opposite bank ranks at tick $i$ are $r_i,s_i$, respectively, the total [`drive`](../formal/LiveTable.lean) displacement is

$$
13n+r_i+s_i+36.
$$

All its lags are zero. Since losing rows never register at the common port, `select` has the same timing as the winning route even if other candidates are active elsewhere.

## 3. Memory lamps and the history depth

For a lit lamp of zero-based index $a$ in `Flow.take`, the call reaches the lamp strip through four pair projections. Next come $a$ single hops, two projections for `jack`, and two sweeps for the open gate. The lamp therefore becomes visible at round $a+8$. Its sibling payload was projected through one pair. Accordingly

$$
(d,e)_{\mathrm{take}(a)}=(1,a+7).
$$

A missing signal is never interpreted as an answer. The lamp vector [`Live.lamps`](../formal/LiveStore.lean) makes exactly one alternative eligible within each relevant group. The library uses indices 0 and 1 on records that have a library. The pop uses indices 2, 3 and 4 when a nonempty tail is required. The continuation uses indices 5, 6 and 7 on a freshly grown record. The other alternatives are blocked at all times by `Flow.off`. Thus `alt`, `loop_done` and `loop_next` follow just the eligible route when it becomes available. Every successful loop continuation is a proper descent, so its size check succeeds. These case splits are given in [`Store.library`, `Store.pop` and `Store.continuation`](../formal/LiveMemory.lean).

The two wrappers each cost two pair projections, giving `toV` cost 5 and `toU` and `toCell` cost 7. A library lookup pays $1+5=6$ for each grown record, then $1+1=2$ at a base record. At tick $i$ the opposite record is exactly $i$ grown links from a base. This follows by induction from [`Heap.initial` and `Heap.advance`](../formal/DirectMemory.lean). Each tick puts the previous opposite record in the new grown record's opposite field, even on a turn.

Launching the call and following the first four projections of [`seek`](../formal/LiveNext.lean) require a cell, another cell, a pair, a cell and a pair, for $2+2+1+2+1=8$. Adding the library and one final projection to the table gives $11+6i$. The base library is at the head of the initial descriptor regardless of $h$. The lookup never walks the initial tape to find it.

## 4. Exact displacement and lag of one tick

The last part is [`continueS`](../formal/LiveMemory.lean). If a nonempty focus tail must be popped, let $u$ count the initial run of turn records reached by following their old-focus fields. This run ends at a base or straight record because the tail is nonempty. Every grown record points to strictly earlier descriptors, and only $i$ records have been allocated before tick $i$. Thus $u\le i$, independently of the depth of the input stack. Popping a base takes just one tail link.

Write $c_i$ for the continuation displacement and $e_i$ for the residual lag of the entire tick.

| Case | Route and costs | $c_i$ | $e_i$ |
|---|---|---:|---:|
| The instruction turns | `take 5` then `toCell` | $1+7=8$ | 5 |
| Straight, empty tail | `take 6`, `toV`, library, right projection | $1+5+6i+2+1=9+6i$ | 5 |
| Straight, pop ends at base | `take 7`, `toU`, $u$ turn links, `take 2` and right projection | $8+8u+2=10+8u$ | 8 |
| Straight, pop ends at straight | `take 7`, `toU`, $u$ turn links, `take 3` and `toCell` | $8+8u+8=16+8u$ | 3 |

Each turn link in the pop costs $1+7$ through `take 4` and `toU`. For clarity, the following verifies the lag column using the formula in Section 1.

* Every lamp in the initial library lookup has lag at most 8, fully absorbed by the subsequent table work.
* On a turn the final seven projections absorb seven of the twelve units of lag from `take 5`.
* In the empty-tail case at least eight projections or other displacement units follow `take 6`, leaving at most $13-8=5$. Each `take 1` in the second library has at least $5+2+1=8$ units following it. Its final `take 0` has two projections left, hence residual lag $7-2=5$.
* In the pop ending at a base the final `take 2` leaves $9-1=8$. Any earlier `take 4` leaves at most $11-7-2=2$, and `take 7` leaves at most $14-7-2=5$.
* In the pop ending at a straight record the final `take 3` leaves $10-7=3$. The contributions of `take 4` and `take 7` are absorbed by the following displacements of at least $7+8=15$.

Adding the launch, library, table and continuation displacements gives

$$
d_i=13n+r_i+s_i+47+6i+c_i.
$$

This counts the actual successful chain in [`Live.one_step`](../formal/LiveNext.lean). Its endpoint is the call representing the next physical tape. At every round after its first appearance the call advances by the same sweep as the rest of the tree.

## 5. Iteration and alarms

Define $D_0=0$ and $D_k=\sum_{i=0}^{k-1}d_i$. All previous lags are absorbed by the next tick since $d_i>8$. Consequently `iter (locate tags) k` first succeeds at $D_k+e_{k-1}$ for $k>0$, and at zero for $k=0$. At round $t$ thereafter it returns exactly the call for tick $k$ aged by $t-D_k$ sweeps. [`readCall_reach`](../formal/LiveDecode.lean) reads the tape at every such age, giving the same first-success formula for `query`.

Let $j_k$ be the first index of the opposite tag in the **original** list. The [alarm path](../formal/LiveAlarm.lean) uses the same initial eight sweeps as launch and the start of `seek`, then two pair projections, $4j_k$ sweeps along the V strip, two for `jack`, and two for the gate. That displacement absorbs the last lag. Its first visible round is therefore

$$
A_k=D_k+14+4j_k.
$$

The wrong indexed tags are blocked throughout by `alarm_off`. A detector accepting any of several control states can of course have fired earlier at another tick.

Finally, $0\le r_i,s_i < m$ and $8\le c_i\le16+8i$ imply

$$
13n+55+6i\le d_i\le13n+2m+61+14i.
$$

Summing proves the claimed lower bound and $D_k\le B(k)$. Since $j_k\le n-1$, the alarm overhead is at most $4n+10$. The same bounds hold for all earlier ticks by monotonicity of $B$. Persistence along the sweep is already part of the transfer calculation. This proves the theorem.

## 6. Counting instructions of the compiled Post machine

For [`Live.Universal.seed`](../formal/LiveUniversal.lean), suppose the finite Post machine makes $T$ successful instructions, including $W$ writes, before encountering an undefined instruction. By [`DirectPost.instruction`](../formal/DirectPost.lean), a move takes one tick. A write moves right and returns left on a second tick, preserving the neighbor. [`DirectTerminal.extend`](../formal/DirectTerminal.lean) adds one tick to signal the undefined instruction. The signal tick is therefore $K=T+W+1$, at most $2T+1$. Its tape and [regular detector](../formal/LiveSignal.lean) are simultaneously available by

$$
B(2T+1)+4n+10.
$$

If a reader also needs $b$ post-signal ticks, replace $2T+1$ in this bound by $2T+1+b$. The parameter $T$ counts the actual finite Post machine in the seed, which may itself interpret a program.

## 7. Reproducible boundary checks

In the [binary increment example](LIVE_DEMO.md), $n=m=150$. For input `110` in least-significant-first order the predicted rounds are as follows.

| Tick $k$ | Bank ranks $(r_k,s_k)$ | $D_k$ | First complete tape query | First opposite-tag alarm |
|---:|---:|---:|---:|---:|
| 0 | (76, 43) | 0 | 0 | 186 |
| 1 | (76, 105) | 2,126 | 2,134 | 2,560 |
| 2 | (75, 104) | 4,320 | 4,328 | 4,750 |
| 3 | (1, 118) | 6,529 | 6,534 | 7,015 |
| 4 | (1, 116) | 8,690 | 8,695 | 9,168 |

The uniform bound gives $B(4)=9{,}328$, hence all five alarms by round $9{,}938$. For a direct check, run `python3 verification/check_sweep_bound.py` from `recursive-emulation/`. The [checker](check_sweep_bound.py) predicts the times from source descriptors, then probes the S root at the proposed round and, when positive, one round earlier. It checks both schedules and two more machines exercising turns and both pop endings. Those finite comparisons test the arithmetic independently of the general argument.
