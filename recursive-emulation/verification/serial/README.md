# Serial pure S and binary choices

These examples accompany [Serial universality and branching computation in the pure S calculus](../../depth-paper/main.pdf). They run single contractions. The demonstrations use Python 3.10+ and a C++17 compiler, with no external packages. Wolfram Language is optional. Run the commands from this directory.

## Start with an increment

~~~sh
c++ -O3 -std=c++17 run_s.cpp -o run_s
python3 -B compile_s.py --machine carry.json -o increment.sdag
./run_s increment.sdag --slots 18 --limit 20000 --literal --trace
~~~

The input `110` represents three with the lowest bit first. The answer `0010` represents four with an extra carry place. The ten events `GGGS10100T` occur after 302, 1,340, 2,524, 3,708, 5,038, 6,651, 8,565, 10,625, 12,831 and 15,183 contractions. The letter `S` in this transcript represents the start token.

The reducer [run_s.cpp](run_s.cpp) takes only the file and a fixed order parameter `--slots`. Record i, numbered from one, stores two earlier indices as little-endian unsigned 32-bit integers. Index zero is S. The final index is the root. Repeating an index stands for literal copies in a finite tree. The format has no control fields or program metadata. The executable uses a high bit for cached normality and stops before its internal index space is exhausted.

Use a file from the compiler, with the printed capacity. The reducer keeps the unchanged ancestors of the active occurrence on a stack. They can be reused until that subtree becomes normal because all earlier choices continue to see the same normality bits. The reader never chooses a redex. The driver stops at the first stop token or the limit. Reaching the limit alone says nothing about future output.

| Option | Effect |
| --- | --- |
| `--snapshot FILE` | Write the final tree in the same binary format, with all cached bits removed. The file may contain unreachable earlier records. |
| `--forward` | Read the frame data in encounter order as in `Explicit.universal`. The default reverses them to recover a guest stack nearest bit first. |
| `--trace` | Include the number of contractions at each receipt. |
| `--literal` | Independently test the final raw prefix word for `1110101000` by composing summaries of subtrees. Each summary retains at most nine leading and trailing bits, a capped length and a hit bit. |
| `--exact` | Continue through a stop up to the specified limit. |
| `--check-each` | After every contraction rescan all non-normal positions. Check the receipt transcript, the visit bound, uniqueness of a pending instruction and that the next contraction uses the same body and argument. Use for small runs. |

All serial runs compare the final pruned traversal with the incremental transcript. The token reader skips initial `G` tokens and reads `S1` followed by the reversed data bits and `T`. A halting-only table can emit `T` without a word frame.

## Machine format

[carry.json](carry.json) and [tiny.json](tiny.json) give complete examples. The fields `state` and `direction` default to 0 and `R`. The list `focus` starts at the current cell and continues in the direction of arrival. The list `opposite` starts at the nearest cell on the other side. Its default is empty. The blank is zero.

`table[q][a]` is `[nextState, writtenSymbol, direction, output]`. Number states and symbols from zero. Use `"L"` or `"R"` and an output in `"stop", "go", "0", "1", "start", "bad"`. Every state and symbol must have an entry. Use `second` with the same dimensions for a second choice. The compiler constructs both finite directories before reduction and does no tape simulation.

## A fixed interpreter across programs

~~~sh
python3 -B compile_s.py --guest flip.json --input 0 -o flip0.sdag
./run_s flip0.sdag --slots 162 --limit 6000000 --literal
python3 -B compile_s.py --guest flip.json --input 1 -o flip1.sdag
./run_s flip1.sdag --slots 162 --limit 6000000 --literal
python3 -B compile_s.py --guest flip.json --input 0 --halt-only -o halt.sdag
./run_s halt.sdag --slots 154 --limit 700000 --literal
~~~

| Guest | Physical states | Symbols | Period | First stop | Word |
| --- | ---: | ---: | ---: | ---: | --- |
| Flip 0 | 40 | 20 | 290 | 949,413 | `1` |
| Flip 1 | 40 | 20 | 290 | 4,657,635 | `0` |
| Flip 0, halt only | 38 | 20 | 282 | 630,058 | No frame |

A guest is a list of rows, each giving the two actions on 0 and 1. Each action is `[nextState, bit, direction]`. A null next state halts after the move. A null action halts in place. The guest tape extends in both directions with zeros and the head starts at the first input bit. [flip.json](flip.json) and [reverse.json](reverse.json) are examples.

[universal.py](universal.py) constructs a fixed 38-state physical table before it sees the guest. The 760 entries are listed in [universal.csv](universal.csv). The program is between two sentinels. Stack tops are the outermost bits. Physical blanks differ from both stored bits. Pop on an empty stack returns zero. Each record has an operation and two transfer fields. The interpreter marks the record, operates on a stack and returns to that mark, then selects the field for the result. A jump counts off a unary index while moving a cursor one record per tally. All temporary marks are restored before the next instruction. The paper gives the simulation invariant.

The [40-state table](universal-word.csv) replaces the halt action by a search for the left sentinel and adds two output states. It emits the **stored guest left stack** bottom first, including stored zeros. Decoding the frame restores nearest-first order. The rest of the tape is outside this output convention. Length-sensitive guest programs should use delimiters. The [Lean binary guest theorem](../../formal/InterpSerial.lean) covers the stored left stack. The [full function theorem](../../formal/InterpExplicit.lean) uses the same physical table with a separate encoding and forward reading.

## The binary loader

Use the following example from the paper to run the closed 21-state encoder. The program writes zero, then one, to the left stack and halts. It works independently of the input.

~~~sh
p=11111111111111110111111111011111111011111011111111111111111011111111011111111011110
python3 -B compile_s.py --program "$p" --input 101 -o loader.sdag
./run_s loader.sdag --slots 162 --limit 360000 --literal --forward
~~~

The compiler writes 3,179,338 pairs. After 329,173 contractions the token string ends in `S101T`. The forward decoder returns `01`. The default stack decoder would give `10`.

To assemble a program, use the twenty symbols in [tape_view.py](tape_view.py) in the order shown there. Write symbol number `i` as `i` ones followed by a zero. The example uses indices `16 9 8 5 17 8 8 4`. The leading dollar and dot already occupy the opposite list. This Python expression produces the same 83 bits.

~~~python
from compile_s import pack
p = pack(["pushL0", "^", "!", ".", "pushL1", "!", "!", "#"])
~~~

On arbitrary program strings the counter wraps after twenty ones and any unfinished final count is discarded. Data bits produce cells `01` and `011`, followed by the fixed suffix `01101111`. The assembler for `--guest` uses its own initial tape, with unframed guest input. See [the writer](../../formal/InterpLoader.lean) and [the theorem](../../formal/InterpExplicit.lean). Existence of suitable program bits for every partial computable function uses a universal source machine supplied by the proof.

## A complete nonconstant binary program

The six records of [the listing](check_complement.py) give the binary file [complement.bits](complement.bits), printed as 309 ASCII digits. The [Lean proof](../../formal/InterpComplement.lean) covers every binary word. The answer is the empty word on empty data and the complement of the last bit on nonempty data. Two loops consume the fixed suffix. The next two pops determine whether data is present and the bit value. A single push reports the result.

~~~sh
python3 -B check_complement.py
~~~

This builds a separate [C++17 reducer](run_compact.cpp) and replays the two runs in [complement.log](complement.log). For a direct run use

~~~sh
c++ -O3 -std=c++17 run_compact.cpp -o run_compact
python3 -B compile_s.py --program "$(cat complement.bits)" --input 0 -o zero.sdag
./run_compact zero.sdag 162 150000000
~~~

The two numeric arguments are the capacity and a maximum number of contractions. An optional `--trace` adds the event times. The reader always uses forward order. Both reducers expect serial compiler outputs. The local observation theorem applies precisely on these orbits.

| Input | Seed pairs | Receipts | First stop | Frame | Answer |
| --- | ---: | ---: | ---: | --- | --- |
| `0` | 3,179,558 | 999 | 146,583,497 | `S11T` | `1` |
| `1` | 3,179,571 | 1,475 | 318,239,559 | `S10T` | `0` |

Every application stores its first 23 prefix bits, computed from the two children. Before an edit the detector receives only that sample from the selected redex. At the end the program checks that the full sequence equals a fresh reading of the final tree. Repeated identical path frames are stored with a multiplicity. A collection reclaims unreachable nodes in the most recent allocation interval. All earlier nodes are immutable, so the roots into that interval are the focus and the frames written since the previous collection. The [tests](test_serial.py) compare the two reducers on smaller runs, including the first million steps of both long examples. The [formal proof of observation](../../formal/DepthLocal.lean) is independent of these implementation choices.

## Branches, configurations and merges

~~~sh
python3 -B compile_s.py --machine branches.json -o branches.sdag
python3 -B run_forks.py branches.sdag --slots 10 --line 010110
python3 -B run_forks.py branches.sdag --slots 10 --cut 0 1 11 01 00 10
python3 -B compile_s.py --machine merge.json --vertices -o merge.sdag
python3 -B run_forks.py merge.sdag --slots 14 --vertices --line 000
python3 -B run_forks.py merge.sdag --slots 14 --vertices --line 110
~~~

The supplied bits select among **legal nondeterministic choices**. They never name directory rows. For `--line` a fork remains committed after the first side fires. For `--cut` request one absent child of a visible history at a time. Both modes show the tape before each action as `[state, directionBit, focus, opposite]`. The root is implicit.

`--vertices` uses the extended label and a passive initial field. The reader [run_forks.py](run_forks.py) recovers the *current* configuration as `[state, left, head, right]` with each side nearest first and trailing blanks discarded. Its `current` method receives only the present tree with its fixed capacity. At histories `00` and `11` the merge machine displays the same vertex `[0, [], 0, []]` at different times. The opposite orientations are immaterial. Inspect [the run log](examples.log) for all examples.

## Wolfram Language

### Two complete computations

From this directory run `wolframscript -file Paths.wls` or `mathics -q -f Paths.wls`. [Paths.wls](Paths.wls) builds the pure S application DAG directly from a machine table and initial tape. It then passes only the DAG and slot count to the serial evaluator. Its final scan reconstructs the complete token list and compares it with the incremental observation. Separate tests of `BeaconQ` exercise the literal substring predicate. [Recorded output](paths.log) uses Mathics3 10.0.1. A native Wolfram kernel run remains unverified.

Both cases use the same two states, two symbols and rightward motion. On the first zero the source enters its second state and emits start. It copies ones as bit 1. The next zero emits bit 0 and returns to the first state. A final one emits stop. The leading 1 is the frame marker. The remainder is reversed at decoding.

| Initial focus | DAG application records | Contractions | Tokens | Answer |
| --- | ---: | ---: | --- | --- |
| `0101` | 15,334 | 3,646 | `S10T` | `0` |
| `01101` | 15,347 | 5,042 | `S110T` | `01` |

The direct table has 10 slots, so these runs use period 138. They exercise the parameterized serial compiler. The separate binary interpreter uses period 290. The [standard parallel demonstration](../wolfram/README.md) runs both innermost and outermost rounds.

The evaluator stores immutable applications in small pages. For each contraction it rebuilds only the affected path. On the test machine the individual Mathics runs took about four and six minutes, including compilation. The exact wall time varies. The test `python3 -B -m unittest -v test_serial.Serial.test_wolfram_paths` independently compiles the table, checks an external tape simulation, runs the C++ reducer, and verifies the literal marker one step before and at the stop.

### Minimal smoke test

[DepthS.wl](DepthS.wl) implements the serial compiler, evaluator, receipt reader, frame decoder and raw substring test. A minimal run in a Wolfram Language session is

~~~wolfram
Get["DepthS.wl"];
$IterationLimit = 2000000;
seed = DepthS`BuildSeed[{{{0,0,0,0}}},{0,1,{},{}}];
DepthS`RunSeed[seed,278]
DepthS`WriteDAG["one.sdag",seed]
~~~

Use integers for direction (left 0, right 1) and token (stop 0, go 1, bit 0 encoded as 2, bit 1 as 3, start 4, bad 5). The minimal run returns `{278,None,{0}}`. [smoke.wls](smoke.wls) also tests the frame and literal marker. Run it from this directory using `wolframscript -file smoke.wls` or `mathics -f smoke.wls`. The recorded test used Mathics3 10.0.1. The minimal seed had 5,101 application records and its exported bytes matched the Python compiler. A proprietary Wolfram kernel was unavailable.

## Compare against Lean

From the project root (two levels above this directory) run

~~~sh
lake build +DepthBisim +DepthCache +InterpShared +InterpHaltPost +InterpComplement
lake env python3 -B verification/serial/check_seeds.py
~~~

[check_seeds.py](check_seeds.py) builds twelve seeds using Python and takes a C++ snapshot after 278 contractions on the one-state example. [CheckSeeds.lean](CheckSeeds.lean) independently specifies the tables and compares every leaf and application against the formal seed definitions. It checks all 309 program bits, 800 word transitions, 760 halting transitions and 415 assembled tapes. [Shared.check_iff](../../formal/InterpShared.lean) proves the comparison for the shared library. The test also checks the entire final tree of the one-state example. A Lean reference evaluator stores a normality bit on applications. The lemma `Reference.check_iff` proves that its comparison succeeds exactly for the result of the formal serial evaluator. The C++ result at step 278 has 46,547,544 leaves. [The log](seeds.log) records the twelve initial comparisons and the final one.

This exercise compares particular outputs of external programs. Neither those programs nor the file parser are premises of the universality proofs. The correctness proof for the [reference evaluator](../../formal/DepthCache.lean) is part of the Nanoda endpoint export.

## Reproduce the checks

~~~sh
python3 -B -m unittest -v
python3 -B examples.py > reproduced.log
cmp reproduced.log examples.log
~~~

The [leftmost-outermost test](test_outermost.py) uses the same four unframed example trees. It checks every snapshot through 512 steps for silence and compares the selected depths. The [Lean proof](../../formal/DepthOutermost.lean) applies at every time.

The [test log](tests.log) covers the serial examples, 63 increments, all 16 one-state binary write-and-move tables, independent interpreter and tape checks, two insertion orders of the 62 edges through depth five, individual histories, loops and merges. [examples.py](examples.py) builds in a temporary directory. The finite tests supplement the [Lean proof replay](../REPLAY.md).
