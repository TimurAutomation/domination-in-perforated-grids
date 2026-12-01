# Domination and enumeration in a periodic perforated king strip

**Timur Bakhodirkhodzhaev**

This work was carried out with the assistance of GPT-6.2.

## Statement
For integer h>=1, let K_h have vertices (x,y) with x in {0,1,2}, 0<=y<3h, except (1,3j+1) for 0<=j<h. Distinct vertices are adjacent iff max(|x-x'|,|y-y'|)=1 (king adjacency). This is one particular periodic perforated strip, not an arbitrary king board, not a shared-vertex octagonal graph, and not the square-adjacency graph General bounds and exact framed families–G.

**Theorem.** The ordinary and independent domination numbers both equal h+1. Every minimum dominating set is independent. There are exactly max(2,h) minimum dominating sets, counted as vertex subsets, without quotienting symmetries.

## Proof
Every row contains its leftmost and rightmost vertices. For each of these two sides, only selected vertices with horizontal distance at most one can cover a side vertex. Each such selected vertex covers an interval of at most three consecutive side rows. Therefore at least h eligible selected vertices are required on each side. Moreover, if exactly h are eligible, their clipped row intervals must each have length three and partition all 3h side rows. A partition into consecutive intervals of length three on [0,3h-1] is unique: the first must start at 0, then the next at 3, and so on. Thus the eligible vertices have vertical coordinates exactly 3j+1, one per j.

Suppose there is a dominating set of size at most h. The side bounds force size h and every selected vertex to be eligible on both sides, hence all have x=1. The equality condition forces y=3j+1, but those vertices were deleted. Consequently the minimum is at least h+1.

For h>=1, the set of h+1 vertices with x=1 and vertical coordinates 0,2,5,...,3h-1 is present, independent, and dominates: first and last rows are covered, each gap is at most three, and each selected middle-column vertex covers all three columns in its vertical interval. Hence the ordinary and independent minima coincide at h+1.

Now take any minimum set D. Let a,b,c be the numbers in columns 0,1,2. Since a+b>=h and b+c>=h with a+b+c=h+1, a,c<=1. If a=1 then exactly h selected vertices are eligible on the right; if c=1 then exactly h are eligible on the left. In either equality case no eligible middle-column vertex is possible, since every eligible selected vertex must be at y=3j+1. For h>=2 we have b=h+1-a-c>=h-1>=1. Therefore a=c=0.

All h+1 vertices of a minimum set for h>=2 are in the middle column. Sort their distinct y-coordinates as y_0<...<y_h. Each is 0 or 2 modulo 3. To cover the first and last rows we must have y_0=0 and y_h=3h-1 (the other possible endpoint rows 1 and 3h-2 are deleted). Every consecutive gap is at most 3. Their sum is 3h-1 over h gaps, so exactly one gap is 2 and every other gap is 3. Conversely each of the h choices of the position of the gap 2 gives a legal present set, covers every row and is independent. Explicitly, for k=0,...,h-1 use y_j=3j-1_{j>k}, j=0,...,h. These sets are distinct. Thus the exact count is h.

For h=1, the same column inequalities hold. If a=c=0, the two middle-column vertices at y=0,2 are forced. If a=1 or c=1, the side equality forbids any middle-column selection, so a=c=1, both at y=1. These two configurations dominate and are independent. This proves the count max(2,h).

## Verification and comparison
The independent original-graph brute-force checker in [the frozen checker](../evidence/king-strip-v1/inputs/check.py) with --king-strip exhaustively enumerates all subsets through size h+1 for h=1,2,3,4, comparing the complete family to the theorem, including independence. A separate exact row-frontier recurrence with diagonal horizontal expansion checks both ordinary and independent minima and counts for h=1..100 (200 cases). Every predicted witness through h=20 is verified directly, and deleting diagonal edges rejects both h=1 witnesses. The finite checks corroborate the analytic all-height proof (king-strip-v1). Complete Lean proof in KingLower, KingStructure, KingPattern and KingExact, using shifted witness rows to force tight centers and propagation of early/late choices around the unique double block. Independent exact specification [formal target](THEOREMS.md) accepted by Lean and NanoDa via Comparator; all 27 hashes matched, wrong count and admitted proof rejected. See [verification](VERIFICATION.md).

Related work: Mertens, "Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph", JIS 27 (2024), article 24.7.6, https://arxiv.org/abs/2408.08053 and https://cs.uwaterloo.ca/journals/JIS/VOL27/Mertens2/mertens12.html, handles full king graphs and related transfer methods. Moore and Mertens, "Domination by kings is oddly even", https://arxiv.org/abs/2407.19344, concerns parity of domination polynomials of full king boards. These are not evidence that the deleted-center strip formula is new. Targeted queries king graph holes domination strip, perforated king grid and Sierpinski carpet king adjacency returned no matching reviewed exact result. These comparisons concern this specific deleted-center strip; the theorem does not classify other lattices.
