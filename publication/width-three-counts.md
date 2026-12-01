# Stabilization of optimal domination counts on width-three perforated strips

**Timur Bakhodirkhodzhaev**

This work was carried out with the assistance of GPT-6.2.

Let H=[0,2]×[0,h-1] and let G(H) be the eight-cell graph of [General bounds and exact framed families](general-bounds.md).

**Theorem.** For h>=9, the ordinary domination number is 6h+2 and there are exactly 7098 minimum dominating sets. For h>=6, the independent domination number is 6h+2 and there are exactly 1152 independent minimum dominating sets.

## Exact transfer

Sweep the fine rows from top to bottom. A state consists of the previous row's selected subset and the subset still requiring domination from the next row. A transition selects vertices of the next occupied row, covers the pending vertices and, in independent mode, forbids adjacent selections. A legal trace ending with an empty pending subset corresponds bijectively to a dominating set.

Each state carries a pair (cost, multiplicity). Combining two prefixes retains the smaller cost; on a tie, their multiplicities are added. This operation is exact because future feasibility and additional cost depend only on the current state. The minimum over terminal states gives the optimum; the sum of multiplicities at that cost counts the distinct minimizing subsets.

The three fine-row occupancy patterns repeat at each coarse height. Subtract six from the cost after each complete coarse-row step. The resulting transfer is stationary, so equality of two consecutive normalized state vectors implies equality at every subsequent height.

| Mode | Equal consecutive heights | Number of states | Terminal normalized cost | Multiplicity |
|---|---|---:|---:|---:|
| Ordinary | 9, 10 | 1490 | 2 | 7098 |
| Independent | 7, 8 | 325 | 2 | 1152 |

The independent terminal value at h=6 is checked separately. Equality includes every state cost and multiplicity, not only the terminal values. This proves stabilization rather than an extrapolation from a sequence of counts.

## Certificates and formal proof

The numerical tables are reproduced by two integer evaluators: simultaneous minimum/count transfer (strip-count-v1/v2) and separate shortest-cost and tight-edge counting (strip-certificate-v1). Changing one multiplicity without altering its cost breaks the vector identity.

StripAlgebra and StripRows prove the score recurrence, stabilization induction and original-graph row semantics. The StripDP–StripResults modules establish the trace bijection and exact table evaluation; StripTrie and StripPrecompute verify the optimized aggregations. The indexed certificates check all 30 ordinary and 24 independent numerical transitions in the kernel. The independent graph statement is [formal target](THEOREMS.md) (ChallengeStripE.lean and SolutionStripE.lean). Both kernels accepted the same exported proof; incorrect count and admitted-proof controls were rejected. See [verification](VERIFICATION.md) for the composite receipt and [technical proof record](../verification/STRIP-GRAPH-RECEIPT.md).

Fixed-width transfer methods precede this work (e.g. Klavžar and Žerovnik, 1996). We use them here for a particular perforated graph and its optimum-set multiplicities; the method itself is not a novelty claim.
