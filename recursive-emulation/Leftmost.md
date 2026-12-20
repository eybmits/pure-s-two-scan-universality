# A separation between observers under leftmost-outermost reduction

**Scope.** The growing blocks supply timing. The pushdown observer supplies program-dependent control. This is a separation between observation models on a particular seed family. Universality with a fixed regular tree detector under conventional leftmost-outermost reduction remains open in this work. For a finite tree reader under standard parallel reduction, see [Theorem 1](referee/main.pdf#page=2).

[Theorems 37 and 38](depth-paper/main.pdf#page=43) use the ordinary [root, left subtree, right subtree](formal/HeadOrder.lean) search, one contraction at a time. The order never consults the observer. The theorem concerns a fixed pushdown observer and a separate seed family.

## A fully specified observer

[Theorem 40](depth-paper/main.pdf#page=49) gives the [explicit version](formal/ClosedUniversal.lean) of both results below. The [21-state writer](formal/ClosedWriter.lean) loads the same program and input as the serial construction. Two additional states load a [mirrored forty-state interpreter](formal/ClosedTape.lean) so the data are read in the correct direction. The choice of a universal source machine in the existence argument enters the binary program. All definitions of the writer, reduction rule and observer are closed. For any fixed program, [regular tree detection still gives only regular languages](formal/ClosedRegular.lean).

Run `python3 -B verification/closed/run_lo.py` from this directory. The [table](verification/closed/program.csv) contains all 23,081 instructions of the fixed two-stack program before conversion to the pushdown. The test reads the [Lean samples](verification/closed/samples.csv), checks their loading independently and executes the table. The [results](verification/closed/run_lo.log) count two-stack instructions. The [309-bit binary program](formal/InterpComplement.lean) gives the complement of the final bit, or the empty word on empty input. [ClosedLO.example_correct](formal/ClosedExample.lean) proves this for every input on the actual orbit with the explicit reader. The executable table test omits the much longer expansion to individual S contractions.

To try a binary input yourself, run `python3 -B verification/closed/run_lo.py --input 1010`. It returns `1`. The optional `--program` takes the same packed binary program as the serial interpreter. The default limit of one million stack instructions per run can be changed with `--limit`. Reaching a limit leaves the outcome undecided.

## The construction with a one-state writer

* [SpineUniversal.universal](formal/SpineUniversal.lean) gives one finite program table fixed before the choice of partial computable function. For each function a binary word selects it. A one-state writer reads that word, a separator and the input in order. The first successful observation returns the exact output. Every later observation returns it as well. If the function diverges there is never a successful observation.
* [SpineUniversal.separation](formal/SpineUniversal.lean) supplies a program for which the one-stack reader detects the halting language. No regular tree detector detects this language on the same inputs. In fact [SpineRegular.regular](formal/SpineRegular.lean) gives a finite right-to-left word recognizer for eventual detection at any fixed program and regular tree target.

The second result rules out a finite-state replacement on this family. It leaves the possibility of a different construction with a regular detector open.

## A small example with individual contractions

Run these commands from this directory using Python 3.

```sh
python3 -B verification/lo_demo.py 01
python3 -B verification/lo_demo.py --test
```

The [example](verification/lo_demo.py) uses a nine-instruction program complementing the last two bits. Its [recorded run](checks/lo_demo.log) first reads `10` at contraction 3,044, and verifies the state through contraction 3,205. The direct computation, counter simulation and one-stack simulation agree. An independent snapshot at every single step agrees with the redex signal history. The tests include an empty output. This example takes data bits directly. It bypasses the universal table. For this same small program, [Lean](verification/closed/ProbeDemo.lean) directly evaluates the trees one step before the first hit, at the hit and at step 3,205. The [results](verification/closed/ProbeDemo.log) agree with Python.

## Where the computation takes place

After one opening step the term emits successive blocks of the following form, with index starting at zero.

```text
M  R^i  data  L  R^(i+1)  data  L
```

S produces the lengths and tags. They are also recoverable from a single current tree. The deterministic pushdown loads the input once. After loading, all copies of the data letters are ignored. The pushdown uses the timing of the R markers to maintain a counter above a stack of symbols. The finite control executes the simulated instructions. The same timing signal supplied externally after loading would suffice. This limitation matters when interpreting universality.

| Main step | Lean modules |
| --- | --- |
| A genuine single-step orbit and the exact signal blocks | [SpineOrbit](formal/SpineOrbit.lean), [SpineSignals](formal/SpineSignals.lean) |
| The current tree alone gives every signal so far. The lookahead is finite. | [SpineSnapshot](formal/SpineSnapshot.lean) |
| One stack and finite control, with no silent stack operations during the scan | [SpinePush](formal/SpinePush.lean), [SpineCounter](formal/SpineCounter.lean) |
| Simulate two binary stacks and reflect every halt | [SpineCompile](formal/SpineCompile.lean), [SpineInstructions](formal/SpineInstructions.lean) |
| The fixed two-stack program and the binary loading convention | [SpineGuest](formal/SpineGuest.lean) |
| One-state prefix writer, top-only rule of width at most four, answer stability and separation | [SpineUniversal](formal/SpineUniversal.lean) |
| Decide all intermediate regular hits by finite summaries | [SpineObserver](formal/SpineObserver.lean), [SpineRegular](formal/SpineRegular.lean) |

The tree reader first uses bounded local tests along the left spine, feeding a deterministic pushdown one signal at a time. The same machine can read the signal stream online. The result does not assume a one-way pushdown over the usual left-first prefix serialization. Section 48 gives separate paper arguments for right-first bracketed input and decidable existence of a single successful snapshot in any supplied regular set of trees.

[Replay the Lean verification](verification/REPLAY.md) or inspect the [exact theorem statements](checks/endpoint-types.log).
