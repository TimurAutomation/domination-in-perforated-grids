# Domination and enumeration in perforated grids

Research by Timur Bakhodirkhodzhaev. This work was carried out with the assistance of GPT-6.2. No independent human peer review is claimed.

A coarse lattice cell is replaced by the eight boundary points of a disjoint 3-by-3 block. Ordinary adjacency is Manhattan distance one; the king-strip paper uses Chebyshev distance one. The original Sierpinski-carpet formula (OEIS A291775) is already known; the subject here is the extension family.

## Read the mathematics

- [Structural domination of perforated block grids](publication/structural-paper.pdf) ([TeX](publication/structural-paper.tex)): incidence bounds, exact rectangle and staircase theorems, arbitrary-mask transfer, separation of ordinary and independent minima.
- [Counting minimum dominating sets](publication/enumeration-paper.pdf) ([TeX](publication/enumeration-paper.tex)): near-square counts, strip stabilization, exponential ordinary growth.
- [Periodic perforated king graphs](publication/king-paper.pdf) ([TeX](publication/king-paper.tex)): independent and ordinary minima and all optimal subsets.
- [Verification supplement](publication/VERIFICATION-SUPPLEMENT.md): exact inputs and acceptance evidence. [Formalization metadata](formalization.yaml).

The original [v1.0.0 release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v1.0.0) is an immutable historical source and proof-export snapshot; the [structural preprint](https://hexagonmath.org/2612.00045v1) and [enumeration preprint](https://doi.org/10.5281/zenodo.24699663) refer to that version. This modular revision is a distinct source snapshot, not a byte-identical replay of v1.0.0. Historical detailed manuscripts and finite computational evidence remain at the tagged release. The articles distinguish exact formal results, analytic consequences and finite computational censuses.

## What the compared declarations say

Write B for the coarse-mask size, gamma and i for minimum dominating and independent dominating cardinality, and c_o and c_i for their separate optimum multiplicities. The 17 named targets are **not 17 distinct new discoveries**; some overlap or supply ingredients.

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

The general port identity and constructive bounds support these theorems; auxiliary finite censuses and stronger analytic corollaries are not additional independently compared declarations. The paper does not claim a universal closed-form classification or worldwide priority.

## Reproduce the finite mathematics without Lean

From the repository root, run python publication/reader-replay.py (Python 3.10+, standard library only) for the eight-block exact minima/counts, all seven strip fixed-point identities and explicit frame/residual witnesses. Run python publication/reader-rup.py --manifest to reconstruct the three exact CNFs and compare their hashes; omit --manifest to replay the frozen RUP refutations (potentially several minutes). --case 1, --case 2, or --case 3 selects a refutation. Do not run these assertion-based checks with -O. These finite reference checks complement the analytic arguments and formal proof; they are not a fresh universal kernel replay.

## Reproduce the formal snapshot

Lean 4.36.0; Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the committed Lake manifest. The exact independently specified module is [ChallengeAll.lean](ChallengeAll.lean); its proof holes are intentional. The proved counterpart is [SolutionAll.lean](SolutionAll.lean), which imports no Challenge. [comparator.json](comparator.json) selects all 17 target names. [source-lock.json](source-lock.json) records the 369 files in the exact accepted dependency closure. The other 19 root modules are retained individual statement/combined-proof modules, not additional unified targets. All 388 use the module system.

In a clean environment with the pinned toolchain and dependencies, run the toolchain's Lake Comparator from the root:

    lake comparator --config comparator.json

The separate unified proof-export release asset contains the already accepted exports and their exact source lock. After extracting it to a separate directory, the same pinned Comparator supports the exact-export route (replace `EXPORT_DIR` with that directory):

    lake comparator --config comparator.json --challenge-from-export EXPORT_DIR/challenge.ndjson --solution-from-export EXPORT_DIR/solution.ndjson

Proposed asset: `unified-proof-exports-v1.1.0-candidate.zip`, SHA-256 `902e038d2ff024101d737153626f0274b144cde5fd7b154fba94d0e24306e019`. It is a separate release artifact, not committed to the source tree. Fresh full replay can take substantial time and memory; the recorded local acceptance is reused only for exact matching inputs. The [Palomar documentation](https://palomar-registry.org/how-to-submit) explains independent replay. The solution export was checked by Lean/NanoDa, Con-Leche, Con-Ron and Lean4Lean on 2 December 2026; the supplement records exact input identity and limits. Neither a local acceptance nor this metadata is a claim of Palomar registration or human peer review.

## Attribution and license

[Author](AUTHOR.md), [licenses](LICENSING.md), [third-party notices](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff). Original code and Lean source: Apache-2.0; original manuscript text: CC BY 4.0 to the extent rights are held. Upstream attribution retained. The public preprints and their original versions must be cited accurately.
