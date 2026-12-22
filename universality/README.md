# The S combinator is computation universal

**Markus Baumann**, Department of Computer Science, Ludwig-Maximilians-Universität München

This directory belongs to the paper **[The S combinator is computation universal](S_combinator_universal.pdf)**.

The combinator S has one reduction rule, `S x y z → x z (y z)`. In 2021 Stephen Wolfram [asked](https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/) whether S alone is computation universal. The paper proves that it is.

Any such claim must answer one objection: is S doing the computing, or is something around it? Here nothing around S can be doing it. The announcement demands that the encoder, the detector and the decoder are too weak for that. The paper goes one step further and rules out the order of reduction as well.

- **Encoder.** Each letter of the input is replaced by a fixed block. The beginning and the end that are added do not depend on the input.
- **Order.** Standard parallel innermost reduction. No controller selects a step. Whatever is read is correct and permanent in every order of reduction, and every order that proceeds in rounds leads to the result.
- **Reader.** One finite automaton for all computable functions. It always halts, and it is fixed before the instructions of the simulated machine are known (addendum to Theorem 1).
- **Control experiment.** In the same order, rules that only copy whole subterms, such as `S → S S`, are not universal, whichever finite automaton is used (Proposition 5).

## What is proved

| The announcement asks for | The paper provides |
| --- | --- |
| An encoder that is not universal | Every letter of the input is replaced by a fixed block. Only a constant end depends on the function. |
| A detector and a decoder that are not universal | One finite automaton does both, for all functions. It always halts, after at most linearly many steps. It is fixed before the instructions of the simulated machine are known. |
| Weaker definition: some order of evaluation carries out any given deterministic computation | Theorem 1, for parallel innermost reduction and all other orders that proceed in rounds. |
| Detector and decoder work on some or on all branches of the multiway system | They are never wrong, on any branch, and they succeed on every cofinal branch. On other branches they can miss the result (Section 10.3). |
| Strong definition: the multiway system of S emulates that of a nondeterministic Turing machine | Theorem 3, in the sense of its statements (a) to (e). Finite automata check what a term displays. Theorem 4 shows why a term has to display several configurations at once. |
| Best case: Wolfram Language code for a compiler that turns a given Turing machine into an initial term, and for the detector and the decoder | [SUniversal.wl](program/SUniversal.wl), printed in Appendix C. The theorems have a written proof and a proof in Lean 4. |

The result does not cover leftmost outermost reduction, one redex at a time (Section 10.3). The announcement does not ask for a particular order.

## Where things are

| | |
| --- | --- |
| [S_combinator_universal.pdf](S_combinator_universal.pdf) | the paper; its source is in [paper](paper) |
| [MainSpec.lean](../recursive-emulation/formal/MainSpec.lean) | the statements in Lean 4, based on the definitions in [StandardSpec.lean](../recursive-emulation/formal/StandardSpec.lean) |
| [MainTheorems.lean](../recursive-emulation/formal/MainTheorems.lean) | their proofs |
| [lean/certificate.log](lean/certificate.log) | the record of the last full check, made by [lean/check.py](lean/check.py) |
| [program/s_universal.py](program/s_universal.py) | encoder, evolution and reader in Python (Appendix B of the paper) |
| [program/SUniversal.wl](program/SUniversal.wl) | the same in the Wolfram Language, for deterministic machines (Appendix C of the paper) |
| [program/SExamples.wls](program/SExamples.wls), [SExamples.log](program/SExamples.log) | four examples for this package, and the output in Mathics |
| [program/examples.py](program/examples.py), [examples.log](program/examples.log) | all numbers in Examples 1 and 2, and the numbers to expect from the Wolfram Language package |
| [program/tests.py](program/tests.py), [tests.log](program/tests.log) | the tests of Section 11.2 |

## Check the formal proof

You need [Lean](https://lean-lang.org) through `elan`. The version of Lean (4.35.0) and of all libraries is fixed in the project.

```sh
cd recursive-emulation
lake exe cache get
lake --reconfigure build MainTheorems
```

In a fresh copy of the repository `lake build MainTheorems` is enough. The option is needed if an earlier version has been built there. This compiles the proof and prints the axioms that each result uses. They are `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.

To see what has been proved, read `StandardSpec.lean` and `MainSpec.lean`. They contain 424 lines and use nothing else but Mathlib.

The full check compiles everything in an empty directory, compares all libraries with the fixed versions, replays the proof with `leanchecker --fresh` and checks it with the independent program nanoda 0.4.19. Both programs are part of the Lean 4.35.0 distribution. Run this from the root of the repository.

```sh
cd recursive-emulation
lake env python3 ../universality/lean/check.py --packages .lake/packages
```

## Run the program

Python 3.10 or later is enough. No libraries are needed.

```sh
cd universality/program
python3 s_universal.py
python3 examples.py
python3 tests.py algebra table successor nondeterministic
```

The first command computes the successor of 7 by reducing a term with 123 568 563 607 leaves. The second one also shows that the same reader reads another function if only the instructions in the term are changed. On our computer the three commands took 14 seconds, 2 minutes and 5 minutes, and at most 6 GB of memory. `python3 tests.py` without names also runs the tests `deterministic` and `orders`. That took about six hours. The test `deterministic` needed up to 18 GB of main memory, and up to 69 GB if one also counts compressed and swapped memory.

## Run the Wolfram Language package

```sh
cd universality/program
wolframscript -file SExamples.wls
```

The compiler takes a Turing machine and its tape in the form of the built-in function `TuringMachine`. The script treats four machines, from a very small one to Example 1 of the paper. The third one is the machine 596440 with two states and three symbols, which was the subject of Wolfram's prize of 2007. The numbers to expect are in [examples.log](program/examples.log).

We had no Wolfram kernel. We tested the package with the free interpreter [Mathics3](https://mathics.org) 10.0.1, which is slow and can only treat small machines. For these the terms have the same number of leaves, and the states become visible after the same rounds, as in the Python program. The smallest example takes a few minutes, and the output is in [SExamples.log](program/SExamples.log).

```sh
EXAMPLE=0 python3 run_mathics.py SExamples.wls
```

## Earlier versions

The first version has been public in this repository since 24 November 2026 (UTC). The releases v1.1.0 and v1.2.0 of 25 November contain the package for the submission to the S Combinator Challenge on that day. They already prove universality under parallel innermost reduction, without a controller. The branch `main`, its history and the releases v1.0.0 to v1.2.0 are kept as they were. The present branch only adds to them.
