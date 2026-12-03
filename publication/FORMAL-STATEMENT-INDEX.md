# Exact formal statements and verification scope

Write B for the coarse-mask size, gamma and i for minimum dominating and independent dominating cardinality, and c_o and c_i for their separate optimum multiplicities. The table maps exact formal declarations to mathematical results and supporting lemmas.

| Exact declaration in ChallengeAll | Plain-language mathematical content |
|---|---|
| OMA.S_oeis_a291775.main | Known carpet baseline: both minima are 2*8^(n-1)+2 for n>=2. |
| M11GSpec.main | Complete framed mask, w,h>=3, a blocked inward diagonal cell in each opposite-corner pair, and exactly two monotone extrema in one diagonal orientation: both minima are 2B+2. |
| M11FSpec.main | Elongated complete frame (w+1<h or h+1<w): ordinary minimum at least 2B+2; exactly that with an independent witness when the stated source-plus-sink count is two. |
| M11RectSpec.main | Full rectangle w,h>=3: both minima 2wh+1 if abs(w-h)<=1, else 2wh+2. |
| M11MaskSpec.main | Complete frame with unique source and sink in both diagonal orientations: both minima 2B+1 iff one of the four normalized staircase thresholds succeeds, else 2B+2. |
| M11CountSpec.main | Number of independent dominating subsets of size 2wh+1: 4(w+h-3) on squares, 2(w+h-3) on adjacent dimensions, zero otherwise, for full rectangles w,h>=3. The zero case is not the true optimum multiplicity of elongated rectangles. |
| M11ResidualSpec.main | With complete frame w,h>=3: a feasible good orientation gives exact 2B+1; no raw feasible orientation and at least one good orientation give exact 2B+2; an interior block without north/west/east neighbors forces the lower bound 2B+2. |
| M11TransferSpec.main | For any finite mask inside the stated nonnegative box with h>0, the exact executable row algorithm returns the minimum and number of minimizing vertex subsets in either domination mode. No polynomial-time claim for varying width. |
| M11GapSpec.main | Specified eight-block example: ordinary witness of size at most 19 and every independent dominating subset has size at least 20. |
| M11GapCountSpec.main | Same eight-block example: (gamma,c_o)=(19,147), (i,c_i)=(20,3834). |
| M11FamilySpec.main | Separated translated copies of that example have exact minima 19n and 20n. |
| M11FrameSpec.main | Specified complete framed 7-by-8 mask of 35 blocks: gamma=74, i=75. |
| M11ConnectedFrame.main | For n>=1, a connected complete framed mask of coarse width 11, height 10n+2 and 56n+22 blocks has gamma<=116n+46 and i>=117n+44-floor(n/2). The gap is at least ceil(n/2)-2; these bounds are not claims of exact minima. |
| M11StripSpecE.main | Full coarse width 3: ordinary minimum 6h+2 and count 7098 for h>=9; independent minimum 6h+2 and count 1152 for h>=6. |
| M11StripSpecG.main | Width 1: minimum 2h+2, ordinary count 98 and independent count 18 for h>=4. Width 2: minimum 4h+2, ordinary count 992 for h>=7, independent count 128 for h>=5. Width 4: at least 2^floor((h-8)/3) ordinary dominating sets of size 8h+2 for h>=8; the rectangle theorem supplies optimality. |
| M11StripSpecG4.main | Full coarse width 4: independent minimum 8h+2, count 4608 for h>=7. |
| M11KingSpec.main | Three-column periodic king graph of height 3h with central vertex deleted from each triple, h>=1: both minima h+1, exactly max(2,h) minima, every ordinary minimum independent. |

The general port identity and constructive bounds support these theorems; auxiliary finite censuses and stronger analytic corollaries are not additional independently compared declarations. The arbitrary-mask algorithm is an exact recurrence, not a closed-form classification.

