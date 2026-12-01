# Domination and minimum dominating-set counts in perforated grids: extensions of the Sierpiński carpet graph (OEIS A291775)

**Timur Bakhodirkhodzhaev · 30 November 2026**

This work was carried out with the assistance of GPT-6.2. No independent human peer review is claimed.

## Abstract

We study finite induced lattice graphs obtained by replacing each occupied coarse lattice point with a disjoint eight-vertex ring of a 3-by-3 square with its center removed. The finite Sierpinski carpet is a special case. We derive general port-incidence bounds, an aspect-ratio dichotomy for full rectangles, and an exact staircase criterion for framed masks with unique diagonal extrema. We enumerate independent minimum dominating sets in near-square rectangles and prove stabilization of ordinary and independent optimum counts in several fixed-width strips. Width four shows a different phenomenon: independent counts stabilize while ordinary counts grow at least exponentially. For arbitrary masks we give a formally verified exact minimum-and-count algorithm and explicit examples separating ordinary from independent domination. A connected full-frame family of fixed coarse width 11 (fine-grid width 33) has unbounded separation. A separate theorem covers a periodic perforated king strip. Proofs combine structural arguments with exact finite certificates; the latter are linked to original-graph semantics in Lean. Detailed proof manuscripts and verification records accompany the statements. The starting point is OEIS A291775 (domination number of the finite Sierpiński carpet graph), whose original conjecture has already been solved publicly.

## 1. Definitions and scope

For a finite coarse mask H contained in the integer lattice, let B=|H|. Replace (a,b) in H by the eight points (3a+u,3b+v), where u,v are in {0,1,2} and (u,v) is not (1,1). Write G(H) for the induced graph on these 8B vertices, with adjacency at Manhattan distance one. Coarse blocks are disjoint; adjacent coarse blocks have three fine edges across a common side. This is not a shared-vertex octagon graph or a Sierpinski product with a single inter-copy edge.

Let gamma(G) and i(G) denote ordinary and independent domination numbers. A dominating set meets every closed neighborhood. An independent dominating set additionally contains no adjacent vertices. Write c_o and c_i for the number of minimum sets in each mode, counted as distinct vertex subsets, not symmetry orbits or proof derivations. A port is one of the four side midpoints in a block.

A complete frame of dimensions w,h contains every boundary coarse cell of [0,w-1] x [0,h-1] and no outside cells. Unless stated otherwise, w,h>=3. A full rectangle contains all wh cells. In the positive diagonal orientation, s and t count blocks lacking both predecessors (west,north) and both successors (east,south), respectively. Reflecting one coordinate gives the other orientation with counts s',t'.

For the original carpet at level k>=2, the coarse mask is the level-(k-1) carpet, and gamma=i=2*8^(k-1)+2. At k=1 the graph is C8 and its minimum is 3. The known original result serves as a baseline, not a new priority claim.

## 2. Research development and proof strategy

The initial finite optimizations suggested a simple diagonal construction but did not prove an infinite theorem. A fractional relaxation at larger carpet levels was too weak, and solver timeouts did not establish infeasibility. The decisive step was to count incidences between selected vertices and ports rather than enumerate all dominating sets.

For every dominating set D contained in G(H), let P denote the set of its graph's ports. Define the defect A = sum over q in D of (2-|N[q] intersect P|), and the surplus E = sum over p in P of (|N[p] intersect D|-1). Equivalently, A counts selected side-midpoints whose opposing port is absent from the graph (not merely absent from D). Every selected vertex covers two ports except for selected exposed side-midpoints, which cover one. Thus

    2|D|-4B = A+E.

Both terms are nonnegative. Four outer sides of a complete frame each require a defect or surplus witness. A deficiency can pay for two sides only at an extreme corner, whereas a surplus can pay for at most one. A tight budget |D|<=2B+1 therefore forces exactly two deficiencies at opposite corners and no port surplus.

In that regime the four port equations of each block imply balance: the two opposite north/south face bits sum to the same value as east/west. Three active sides of a complete coarse square are impossible because four excluded fine corners would require four selected ports but only three are available. Propagating these constraints forces a staircase. This yields lower bounds, then explicit independent witnesses, and finally exact counting by rigidity. Tests exposed that raw staircase existence alone is insufficient on masks with extra extrema; the restricted criterion and an explicit leaf obstruction replaced that overly broad conjecture.

For counts outside the tight-budget regime, we used exact row-frontier transfer. A state retains the last selected row and its undominated vertices; all earlier rows are already covered. The next selection must cover the pending vertices and respect occupancy, plus independence when requested. The state stores the smallest cost and the number of prefixes with that cost. On equal cost, counts are added rather than discarded. Each selected subset corresponds to exactly one legal row sequence with empty final pending mask. Consequently the method computes both the minimum and its multiplicity. Normalized full-state equality, not repeated terminal values, proves stabilization by induction.

For finite separation examples, we combined direct original-graph witnesses, integer optimization, a port-budget SAT encoding with independently checked RUP refutations, and exact min-sum decision-diagram elimination. The formal elimination certificate proves local factor identities and accounts for every original factor exactly once; its semantic bridge proves the lower bound for actual selected vertex sets. Solver success alone is not used as a proof of an advertised infinite statement.

The formal proof follows the mathematical structure: geometric residue lemmas, port bounds, staircase rigidity, counting bijections, exact transfer and decision-diagram identities. The verification record distinguishes proof acceptance from computational experiments and unsuccessful runs.

## 3. Structural classification and near-square counts

### General bounds and exact framed families

For every finite H,

    2B <= gamma(G(H)) <= i(G(H)) <= 2B + min(s+t,s'+t').

The lower bound follows because there are 4B ports and every selected vertex covers at most two of them. For the upper bound select the two diagonal corners (0,2),(2,0) per block. Add (0,0) at each source and (2,2) at each sink in that orientation. The only initially uncovered corners are precisely those lacking the corresponding predecessor or successor. Added corners have no selected neighbor, so the cover is independent. Reflection gives the second upper bound.

For a complete frame, gamma>=2B+1. If both pairs of opposite extreme corners contain a blocked corner (the inward diagonal block is missing), gamma>=2B+2. Indeed the tight budget forces opposite corner deficiencies; at a blocked corner, the adjacent block's port-balance equation cannot hold with the required zero side bits. When min(s+t,s'+t')=2, the independent construction matches the lower bound, giving gamma=i=2B+2.

Example: odd-by-odd frames of dimensions 2r+1 and 2s+1, r,s>=2, with a subset of odd-odd interior cells deleted including the two specified adjacent-corner blockers, give a nonrecursive family of exact masks. The 2^(rs-2) mask count is an elementary combinatorial corollary (not a separately advertised kernel-count theorem). On a 5-by-5 mask deleting all four odd-odd cells the optimum is 44; deleting only the two top blockers gives 48.

Detailed argument: [General bounds and exact framed families](general-bounds.md). Lean sources: [Generalization](../Generalization.lean), [Geometry](../Geometry.lean). Independent exact framed target: [ChallengeGeneral](../ChallengeGeneral.lean) [formal target](THEOREMS.md). The independent specification covers the exact framed theorem.

### All full rectangles

For all full coarse rectangles w,h>=3,

    gamma=i=2wh+1   if |w-h|<=1;
    gamma=i=2wh+2   otherwise.

The tight-budget staircase can meet the opposite extreme corner only if the dimensions differ by at most one. For near-squares an explicit alternating staircase modification of the diagonal cover supplies an independent cover of size 2wh+1. For elongated rectangles the general upper construction and the stronger staircase lower bound agree.

Examples: 3x3 ->19; 3x4 ->25; 3x5 ->32; 4x4 ->33; 4x6 ->50.

Detailed proof: [Rectangular domination](rectangular-domination.md). Lean: [Frontier](../Frontier.lean), [Near](../Near.lean). Target: [ChallengeRect](../ChallengeRect.lean) [formal target](THEOREMS.md).

### Exact framed-mask recognition with unique extrema

Suppose a complete frame has exactly one source and one sink in each diagonal orientation. The minimum is either 2B+1 or 2B+2, and ordinary and independent minima coincide. The smaller value occurs if and only if one of the four normalized staircase orientations is admissible.

In an admissible orientation h=w or h=w+1, and all alternating path cells A_j=(j,j), B_j=(j,j+1) must exist. Number the consecutive path blocks 0,...,L-1. Exactly one switching block selects two active ports, while each other path block selects one. A missing before-support forces the switch index k to be at least that block's index; a missing after-support forces k to be at most that index. Thus an integer k exists precisely when the maximum lower requirement is no larger than the minimum upper requirement. The converse construction retains diagonal corners off the path and chooses the incoming/outgoing port pattern on the path; unique extrema guarantee all remaining off-path corners are covered. It is independent. If all orientations fail, the matching +2 upper and lower bounds apply.

Testing the four orientations takes O(B) expected hash-set operations on valid input, not a worst-case bit-complexity claim. Enumerating all witnesses has additional output cost. The full-rectangle theorem is a special case.

Detailed proof: [Framed-mask recognition](framed-mask-recognition.md). Lean: [MaskClassifier](../MaskClassifier.lean), [MaskWitness](../MaskWitness.lean), [MaskExact](../MaskExact.lean), [MaskGlobal](../MaskGlobal.lean). Target: [ChallengeMask](../ChallengeMask.lean) [formal target](THEOREMS.md).

### Exact independent optimum multiplicities

For a full m-by-m rectangle, m>=3, c_i=8m-12. For m-by-(m+1), m>=3, c_i=4m-4. These counts refer to optimum subsets of size 2wh+1.

Independence gives even parity of active edges on complete coarse squares. Together with boundary bits and balance, this determines the staircase uniquely for each normalized orientation. Inactive shared faces propagate the corner orientation throughout the off-path segments. All remaining freedom is the switching index k in [1,L-2]. There are four allowed orientations for a square and two for a near-square; their opposite boundary-stub choices are distinct. Hence 4(2m-3) and 2(2m-2), respectively.

For elongated rectangles no independent cover of size 2wh+1 exists. This zero is not the number of actual +2 optima. No formula for all ordinary near-square optimum counts is claimed here.

Detailed proof: [Near-square independent counts](near-square-counts.md). Lean: [CountRigidity](../CountRigidity.lean), [CountExact](../CountExact.lean), [CountCard](../CountCard.lean), [CountGlobal](../CountGlobal.lean). Target: [ChallengeCount](../ChallengeCount.lean) [formal target](THEOREMS.md).

## 4. Stabilization of minimum-set counts at coarse width three (E)

For a full 3-by-h rectangle,

| Mode | Domain | Minimum | Number of minimum subsets |
|---|---|---:|---:|
| Ordinary | h>=9 | 6h+2 | 7098 |
| Independent | h>=6 | 6h+2 | 1152 |

The fixed three-row occupancy pattern repeats; normalizing costs by subtracting 6 per coarse step yields a stationary deterministic transfer. The ordinary full normalized vectors coincide at h=9 and h=10 (1490 states). The independent vectors coincide at h=7 and h=8 (325 states), and h=6 is certified separately. Equality includes every cost and multiplicity, not merely the terminal totals. The legal-row-sequence bijection and exact score recurrence lift those finite identities to the infinite theorem.

Two evaluators check the tables: simultaneous min/count transfer and separate shortest-cost/tight-edge counting. Lean contains the original-graph semantics, generic stabilization induction and numeric certificates (30 ordinary and 24 independent transitions). A changed multiplicity or target is rejected. See [Width-three optimum counts](width-three-counts.md), [StripAlgebra](../StripAlgebra.lean), [StripIndexed](../StripIndexed.lean) and [ChallengeStripE](../ChallengeStripE.lean) [formal target](THEOREMS.md).

## 5. Arbitrary masks, counterexamples and unbounded separation (F)

### Beyond unique extrema

In a complete frame, a good orientation (one source and one sink) with a feasible raw threshold implies gamma=i=2B+1. If all four raw thresholds fail and at least one good orientation exists, gamma=i=2B+2. An interior block missing its north, west and east neighbors prohibits the tight budget. These results extend the framed-mask recognition theorem without claiming a complete structural formula for arbitrary holes. The raw criterion without its hypotheses fails: the 9x9 mask excluding (6,1),(5,2),(7,2) has B=78 and gamma=i=159; its exact finite RUP lower and original independent witness are computer-certified, not a separate pure Lean theorem. The general port-budget reduction and exact replay are described in [Arbitrary masks and unbounded separation](arbitrary-masks-and-separation.md).

### Exact finite algorithm

For every finite coarse mask in a nonnegative w-by-h box with h>0, the executable row transfer returns a pair (k,c), where k is the exact minimum and c is the number of minimizing original-graph subsets, for ordinary or independent mode. No frame or connectivity assumption is required. The semantic theorem proves witness existence, a lower bound against all feasible sets, and exact cardinality of the optimum family. This is an exact algorithm, not a universal closed-form expression or a polynomial-time claim for varying width.

Lean: [MaskTransfer](../MaskTransfer.lean) [formal target](THEOREMS.md). Independent specification: [ChallengeMaskTransfer](../ChallengeMaskTransfer.lean).

### An eight-block separation

Let H be the eight coarse points
{(0,0),(0,1),(1,1),(1,2),(2,0),(2,1),(2,2),(3,1)}.
Its induced graph has 64 vertices. Exactly

    gamma=19, c_o=147;
    i=20, c_i=3834.

The formal exact transfer computes the two optimum pairs; the graph bridge excludes any smaller feasible set. A disjoint union of n separated translated copies has gamma=19n and i=20n, by component additivity. This latter consequence is routine once the finite example is established.

Sources: [MaskGap](../MaskGap.lean), [MaskGapOrdinary](../MaskGapOrdinary.lean), [MaskComponents](../MaskComponents.lean), [MaskGapFamily](../MaskGapFamily.lean). Targets: [ChallengeMaskGapCount](../ChallengeMaskGapCount.lean) and [ChallengeMaskFamily](../ChallengeMaskFamily.lean).

The supplementary finite census examined all 533 free connected polyominoes through eight cells (up to translation, rotation and reflection): none through seven exhibited a gap; three eight-cell shapes did. This minimality statement is based on exact finite enumeration and independent replays, not a separately formalized exhaustive enumeration theorem. See Section 8.

### Separation with a complete frame

Let M be the complete coarse 7x8 perimeter plus nine cells
{(1,2),(2,2),(2,4),(3,2),(3,3),(3,4),(3,5),(4,3),(4,4)}.
This connected mask has 35 blocks and 280 fine vertices. Exactly gamma=74 and i=75.

Explicit dominating witnesses establish the upper bounds; formal decision-diagram elimination establishes the lower bounds. The semantic certificate uses costs, domination clauses and (for independent mode) adjacency exclusions on original vertices. The local identities are composed with exact one-use factor accounting. Independent RUP/LRAT and direct optimization give additional finite checks, not substitutes for the formal proof.

Lean: [FrameGapExact](../FrameGapExact.lean), [FrameGapWitnessChunked](../FrameGapWitnessChunked.lean), [DecisionElimGraph](../DecisionElimGraph.lean), [DecisionElimRel](../DecisionElimRel.lean) and generated proof modules. Exact target: [ChallengeFrameGap](../ChallengeFrameGap.lean).

### Connected fixed-width family with unbounded gap

For n>=1, use the complete frame of [0,10] x [0,10n+1]. Place the copy M_j=M+(2,2+10j) for j=0,...,n-1 and add connector (1,3+10j). The resulting mask H_n is connected, has width 11 and height 10n+2, and contains 56n+22 blocks. Each module has exactly one coarse adjacency to its exterior, across the west face of its block (0,1).

A finite interface lemma states that any independent subset of M dominating every vertex except possibly R={(0,3),(0,4),(0,5)} must have size at least 75. This allows arbitrary external assistance on the interface. An ordinary cover of size 74 containing (0,5) exists. Both facts have original-graph Lean proofs.

For the ordinary upper bound, choose two diagonal corners per frame block and two extreme exceptions; place the 74-vertex witness in every module and two diagonal corners in every connector. The two remaining connector corners are covered by the frame and the module. The count is

    gamma(G(H_n)) <= 2(20n+22)+2+76n = 116n+46.

For the independent lower bound, the interface lemma forces at least 75 selected vertices in each module. The remainder contains 21n+22 coarse blocks and therefore 4(21n+22) ports. At most n of these ports can be dominated from a module. Every selected vertex in the remainder covers at most two remainder ports. Thus

    i(G(H_n)) >= 75n+2(21n+22)-floor(n/2)
              = 117n+44-floor(n/2).

Subtracting gives i-gamma >= ceil(n/2)-2, unbounded for fixed width 11. For n>=5 this bound is positive. We do not assert exact minima for H_n.

The full parametric construction, connectedness of the coarse mask, cardinality, ordinary upper and independent lower bounds are proved in [ConnectedFrameFinal](../ConnectedFrameFinal.lean) [formal target](THEOREMS.md), with standard permitted axioms. Since each ring is connected and every coarse adjacency supplies fine edges, coarse connectedness entails connectedness of the original graph. The exact independently authored statement is [ChallengeConnectedFrame](../ChallengeConnectedFrame.lean); the detailed local proof and certificate route are in [CONNECTED-FRAME-GAP](../verification/CONNECTED-FRAME-GAP.md).

### Further exact framed classes and finite censuses

For every complete-frame 3-by-h mask with h>=3, both diagonal orientations have unique extrema: every interior center-column block has its left and right neighbors, while boundary columns and boundary rows supply the required predecessors and successors. Thus the framed-mask recognition theorem applies. For h>=5 the aspect-ratio obstruction excludes every +1 staircase, giving gamma=i=2B+2. For h=3,4 an eligible staircase contains every interior center-column block. Hence gamma=i=2B+1 precisely for the full rectangle, and 2B+2 otherwise.

All 16 framed 4x4 masks and all 64 framed 4x5 masks are connected and have exact minima recorded. Of the 512 framed 5x5 masks, 496 are connected; the other 16 consist of a frame component and an isolated central C8. The only possible disconnected coarse cell is (2,2), with all four axial neighbors deleted. Removing it gives one of the classified connected masks; additivity supplies the extra minimum 3 for both modes. These results concern exact minimum sizes, not complete optimum-count enumeration. The recorded finite certificates and analytic deductions are separate from the independently exported theorem targets.

## 6. Other fixed widths and the failure of universal stabilization (G)

For full coarse strips the following stabilized counts are exact:

| Width | Mode | Domain | Minimum | Count |
|---:|---|---|---:|---:|
| 1 | Ordinary | h>=4 | 2h+2 | 98 |
| 1 | Independent | h>=4 | 2h+2 | 18 |
| 2 | Ordinary | h>=7 | 4h+2 | 992 |
| 2 | Independent | h>=5 | 4h+2 | 128 |
| 4 | Independent | h>=7 | 8h+2 | 4608 |

The complete normalized vector equalities for w=1 are at heights 4/5 (13 ordinary and 10 independent states); for w=2 at 7/8 (139 ordinary states) and 5/6 (55 independent states). For w=4 independent, equality at 8/9 involves 1900 states, with height 7 checked separately. The same row semantics and induction as E prove all later heights.

For width four ordinary mode, for every h>=8 the number of optimum subsets is at least 2^floor((h-8)/3). To see the mechanism, write h=8+3k+r, 0<=r<3. At a fixed boundary state s=(2124,769), there is a one-coarse-row loop A of cost 8 and a three-coarse-row loop B of cost 24. A prefix P of six coarse rows and cost 49 reaches s; a two-coarse-row suffix Q of cost 17 leaves no pending vertices. At each of k positions choose AAA or B, then use r copies of A and Q. The length is 3h fine rows and cost is 8h+2, known optimal by the rectangle theorem. The two equal-length words begin with different row masks, so binary choices inject into distinct original subsets. This is an all-height proof, not extrapolation. More generally the same words give the stronger analytic lower bound f(h-8), where f(0)=f(1)=f(2)=1 and f(t)=f(t-1)+f(t-3); neither bound is claimed to count all ordinary optima. The exponential bound is the independently verified Lean target.

The full row words, small-height exceptional counts and certificate tables are in [Strip counts and growth](strip-counts-and-growth.md). Lean: [StripPump](../StripPump.lean), [StripResults](../StripResults.lean) and generated numeric certificates. Targets: [ChallengeStripG](../ChallengeStripG.lean) and [ChallengeStripG4](../ChallengeStripG4.lean). The finite exceptional counts are distinguished from the stabilized theorem.

## 7. A periodic perforated king graph (H)

Let K_h contain columns x=0,1,2 and rows 0<=y<3h, deleting (1,3j+1) for 0<=j<h, with king adjacency (Chebyshev distance one), h>=1. Then

    gamma(K_h)=i(K_h)=h+1,
    c_o=c_i=max(2,h),

and every minimum dominating set is independent.

Each side column has 3h vertices, requiring at least h selected vertices horizontally eligible to cover it. Equality forces disjoint intervals of three rows centered at rows 3j+1; those middle-column vertices are absent. A cover of size h is impossible. A middle-column cover with h+1 vertices exists. For h>=2 the side inequalities and the deleted centers force all minimum selected vertices into the middle column. The first and last selected rows are 0 and 3h-1; the h consecutive gaps sum to 3h-1 and each is at most three. Exactly one gap has length two and all others three. Every choice of the short gap is independent and dominates. For h=1 the two possibilities are the top/bottom middle cells or the two side midpoints.

Detailed proof: [Periodic perforated king strips](periodic-king-strips.md). Lean: [KingLower](../KingLower.lean), [KingStructure](../KingStructure.lean), [KingPattern](../KingPattern.lean), [KingExact](../KingExact.lean). Target: [ChallengeKing](../ChallengeKing.lean) [formal target](THEOREMS.md). This is a separate graph definition, not an unrestricted extension to other lattices.

## 8. Experimental evidence and falsification

These computations supplement the theorem proofs. A finite experiment is not an infinite proof; a timeout or unknown status is not a lower bound. Counts refer to their stated scopes and may overlap across campaigns.

| Campaign | Evidence and result |
|---|---|
| Original and generalized bounds | 1257 mask cases in generalization-v1; 15 direct MILP optima; explicit witnesses and blocked-corner counterexamples. |
| Staircase classification | 60 original-vertex MILP feasibility comparisons for the earlier exact reduction, 1024 brute-force 2-SAT controls; 116 ordinary masks in ordinary-classification-v1, 101 conclusive comparisons and 15 UNKNOWN limits retained. |
| Exact row counts | 512 induced fine 3x3 masks, 19683 brute subsets and 1024 ordinary/independent oracle comparisons (exact-count-v1). |
| Framed finite masks | All 16 framed 4x4 and 64 framed 4x5 masks, and 512 framed 5x5 masks (496 connected, 16 with an isolated C8) have exact minima recorded. The 5x5 connected residual replay checked 58730 RUP additions and direct witnesses. These finite censuses are not all pure Lean enumeration proofs. |
| Minimal-gap census | 533 free connected polyominoes through size 8; three inequivalent separating masks at size 8, no smaller example in this census. Exact transfer and independent enumeration replays. |
| 35-block framed gap | Direct upper witnesses; RUP 1741 and 10481 additions, independent LRAT runtime replays and exact decision-diagram proof of 74/75. |
| Connected family | Relaxed interface RUP 8507 additions, truncated certificate rejected; direct construction controls n=1,2,3,5,8,12. Full parametric Lean proof, not an inference from those six examples. |
| Strip growth and counts | Two integer recurrence evaluators, normalized full-state equality, 765 direct width-four pumping controls, count/loop mutations rejected. |
| King strip | Exhaustive optimum enumeration for h=1..4 and separate transfer controls for h=1..100 in both modes. |

Supplementary computations are in the named evidence runs and [counterexample audit](../verification/COUNTEREXAMPLE-AUDIT-2026-11-30.md). The detailed F paper describes the residual-class screening and exact leaf certificate. Retain the distinction between tested theorem premises, independent finite solver comparisons, solver-free certificates and unconditional formal proofs.

## 9. Formal verification and reproducibility

Lean 4.36.0, mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The final solution statements use only propext, Classical.choice and Quot.sound. Challenge files state the target separately; their admitted placeholder is not imported into the solutions. Comparator checks statement equivalence and allowed axioms, then NanoDa and the default exported Lean kernel. Wrong-statement and admitted-proof rejection tests are recorded where performed.

All main theorem targets passed Lean, NanoDa and the exported default kernel. The final connected-family theorem passed a complete Comparator invocation. The width-three enumeration has a composite acceptance record on identical exports, rather than a single uninterrupted Comparator exit-zero receipt. The [verification record](VERIFICATION.md) links the exact targets, receipts and scope limitations.

## 10. Related work, novelty and limitations

Allan Bickle's OEIS A291775 conjecture (2024) and independent diagonal construction are the starting point: https://oeis.org/A291775. The original exact theorem has already been publicly solved. See Is It Solved? IIS:2611.00403, submitted 2026-11-29, https://isitsolved.com/journal/2611.00403/the-domination-number-of-the-finite-sierpinski-carpet-graph, and Left to Solve merged PR https://github.com/lefttosolve2/open-math-agents/pull/77207. Its port-incidence and corner-hole reasoning closely overlaps the original foundation. No first-solution or exclusive-priority claim is made for that theorem.

Relevant comparison literature includes domination of ordinary unperforated grids (Goncalves et al., DOI 10.1137/11082574), independent domination of grids (Crevals and Ostergard, DOI 10.1016/j.disc.2015.02.015), Mertens, Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph, JIS 27 (2024), article 24.7.6, and octagonal chains/grids with shared vertices (Mihajlov Carevic, DOI 10.3842/umzh.v76i12.7995). Those geometries or objectives differ. Transfer matrices, SAT certificates, component additivity and decision diagrams are established methods, not inventions of this research.

The bounded source review found no exact match for several extension statements, but not all relevant full texts were accessible; priority is unresolved. The main candidate contributions are the exact rectangular/staircase characterization, optimum multiplicities and stabilization/growth distinction, and separation on connected full-frame fixed-width graphs. No claim is made of a universal closed form for arbitrary masks, a complete count formula for wider ordinary strips, or a full classification of other lattices.

## 11. Conclusion

The extension program shows that ordinary and independent domination agree on several large structured classes, but not on arbitrary masks, even when connected with complete exterior frames and fixed width. The same graph semantics support explicit structural proofs, exact enumeration and kernel-certified finite computations.
