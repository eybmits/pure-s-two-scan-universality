# Incrementing a binary number by recursive pure S reduction

Run the following commands from `recursive-emulation/` with Python 3.10 or later and assertions enabled. Both programs use only the standard library. The second runs the regression suite.

```sh
python3 verification/live_demo.py 110
python3 verification/test_live_demo.py
```

Try `111` for overflow, `""` for the empty tape or `110 --rounds 7014` to see an incomplete computation. Add `--save increment.dag` to export the initial tree as a list of application edges. The default horizon is 10,000 parallel rounds.

## What happens

The bits are least significant first. Input `110` denotes 3. The machine starts in state 0 with a carry. Every transition moves right. The blank symbol is 0.

| State | Read 0 | Read 1 |
|---|---|---|
| 0, carry set | Write 1, enter state 1 | Write 0, stay in state 0 |
| 1, carry clear | Write 0, stay in state 1 | Write 1, stay in state 1 |

On each step the old head cell becomes the top of the opposite stack. A lit port on that stack exposes the new control and the written bit. The same address procedure works under parallel innermost and parallel outermost reduction.

| Parallel round | First newly visible report | Written bits so far |
|---:|---|---|
| 186 | Initial opposite stack, state 0 | Empty |
| 2,560 | State 0 writes 0 | `0` |
| 4,750 | State 0 writes 0 | `00` |
| 7,015 | State 1 writes 1 | `001` |
| 9,168 | State 1 copies the blank | `0010` |

The program reads two different results from separate queries at the original seed.

* `carry_result` returns the changed prefix `001` as soon as the carry clears. This reader receives no input length or step count. It follows strictly descending addresses until the first state-1 lamp. If the necessary lamp is still absent it returns no answer. Any higher bits beyond that prefix are unchanged.
* `stream` requests one more write than there are input bits. This gives a fixed width for the sum including possible overflow. Here `0010` denotes 4. The tape machine keeps copying after the carry clears.

Neither output procedure decodes the stored stacks. Both use the same passive successor locator. The test suite also decodes both complete stacks separately as a cross-check.

## What the simulator evaluates

The compiler in [live_demo.py](live_demo.py) implements the finite [Live.input](../formal/LiveNext.lean) construction with two states and two symbols. It uses all 150 tags from [Alphabet.tags](../formal/DirectMemoryRoute.lean) and all 22,500 tag pairs in [Live.table](../formal/LiveTable.lean). It includes impossible and unselected cases. The default seed contains 4,111,162,493 leaves when expanded. Only 79,690 distinct applications are needed when identical subtrees are shared.

The compiler serializes the seed and reloads it before reduction. Node 0 denotes S. All other nodes encode applications of earlier nodes. No state labels, instructions, markers as metadata or expected paths travel with the edges. Structural information such as the color of a term is recomputed from those edges. The compiler builds syntactic markers inside the pure S term as specified by [Live.head](../formal/LiveStore.lean).

A snapshot is a term together with a remaining number of sweeps and the chosen order. It denotes the **entire** tree at that round. The simulator performs ordinary parallel contractions until it encounters a normal term or a protected application. At a protected application the left operand has color 34. This color persists under S contraction and rules out any contraction across that application. Accordingly, for either sweep F,

```text
F^k(app(l,r)) = app(F^k(l), F^k(r))    whenever color(l) = 34.
```

This is the identity [Shield.Sweep.on_dark](../formal/ShieldPath.lean#L52) with the color invariant from [ShieldCore](../formal/ShieldCore.lean). Both children inherit all remaining sweeps. The program evaluates a child when queried. It does not eagerly materialize every occurrence at round 10,000. A fresh query can inspect either side, including positions outside the common ports. The [locator](../formal/LiveMemory.lean) and [lamp reader](../formal/LiveAlarm.lean) never receive the transition table. They query protected edges on a single snapshot. This is a finite executable test of a particular machine. The Python implementation is separate from the Lean proof and the existential universal machine of the main theorem.

## Regression tests and a limitation

The [test suite](test_live_demo.py) checks the following points.

* A separate literal reducer agrees with the lazy representation on the whole sample tree at every round from 0 through 22 under both schedules. A nested redex fixture distinguishes the schedules.
* At each listed round the next alarm is visible, and one round earlier it is absent. A third machine whose state remains 0 yields no carry-clear signal at round 10,000.
* All eight three-bit inputs produce the correct four-bit increment. The empty tape yields 1. A second transition table reverses direction, revisits written cells and complements their contents. Across those ten cases and both orders the 94 sampled complete tape configurations agree with an ordinary two-stack interpreter invoked after the two S runs.
* The first focus lookup has tag index 76. Row 74 stays blocked at the common port after 151 repeated segments, yet an alternative installation is visible after 153 segments. The separate diagnostic deliberately takes that other address. This is the limitation proved in [LiveLimit](../formal/LiveLimit.lean). Only the common ports are used in both output readers.
