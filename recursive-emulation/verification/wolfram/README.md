# Three-row pure S router in Wolfram Language

Keep `PortRouter.wl`, `check_ports.wls` and `head-algebra.txt` together. From their directory run either command.

```sh
wolframscript -file check_ports.wls
mathics -q -f check_ports.wls
```

This is the three-row example from `verification/port_demo.py`, implementing the empty-segment case of `LiveRouter.lean`. The two executable implementations are independent. The Wolfram Language code reads only the 35-state observation table. It constructs its own pure S terms and expected command terms. The table and the key play no part in selecting contractions.

## Reading the result

Each 304-leaf input contains three commands and a gate strip with exactly one open gate. Rows and rounds start at zero. The reader probes row i at the path formed by i right edges, one left edge, four right edges, then LRRL. Each edge requires a left child of color 34. A closed path returns `None`. The reader receives only the current term and the number of rows.

| Gate key | First open round | Open row | Leaves in the exposed call | Leaves in the full tree | Last checked round |
|---:|---:|---:|---:|---:|---:|
| 0 | 11 | 0 | 142 | 18,178 | 14 |
| 1 | 12 | 1 | 166 | 22,573 | 15 |
| 2 | 13 | 2 | 190 | 27,792 | 16 |

The harness checks structural equality of the first call with the expected term. It also checks that no other row is open at the common port and that the selected row stays open for three more rounds. A separate diagnostic tries depths 1 through 7 in place of four. It finds all three commands at depths 4 − i + key. This shows why the common-port qualification matters.

## Reduction and scope

The package interns immutable application pairs. Node 0 denotes S. Identical IDs mean identical fully expanded syntax. Memoization uses the old node and the strategy. Every round applies S x y z → x z (y z) at every selected occurrence, including both branches on a descent. PI contracts innermost sites in parallel. PO contracts outermost sites in parallel. A separate nested-redex test distinguishes these two strategies. The counts in the shared arena include intermediate terms and the comparison fixtures.

The example tests a routing component over finite runs. It establishes no general theorem about other inputs, arbitrary reduction orders or full universal computation. The recorded test used Mathics3 10.0.1. A run under the proprietary Wolfram kernel remains unverified.
