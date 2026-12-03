# Domination and enumeration in perforated grids

Research by Timur Bakhodirkhodzhaev. This work was carried out with substantial assistance from GPT-6.2.

A coarse lattice cell is replaced by the eight boundary points of a disjoint 3-by-3 block. Ordinary adjacency is Manhattan distance one; the king-strip paper uses Chebyshev distance one. The original Sierpinski-carpet formula (OEIS A291775) is already known; the subject here is the extension family.

## Read the mathematics

- [Domination in perforated block grids: structural extensions of the Sierpinski carpet graph (OEIS A291775)](publication/structural-paper.pdf) ([TeX](publication/structural-paper.tex)): incidence bounds, exact rectangle and staircase theorems, arbitrary-mask transfer, separation of ordinary and independent minima.
- [Counting minimum dominating sets in perforated grids derived from the Sierpinski carpet graph](publication/enumeration-paper.pdf) ([TeX](publication/enumeration-paper.tex)): near-square counts, strip stabilization, exponential ordinary growth.
- [Domination and minimum dominating-set counts in a periodic perforated king graph](publication/king-paper.pdf) ([TeX](publication/king-paper.tex)): independent and ordinary minima and all optimal subsets.
- [Verification supplement](publication/VERIFICATION-SUPPLEMENT.md): exact inputs and acceptance evidence. [Formalization metadata](formalization.yaml).

The [original release v1.0.0](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v1.0.0) and [v1.1.0](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v1.1.0) preserve their original source and paper versions. Earlier scholarly records are [Hexagon structural v2](https://hexagonmath.org/2612.00045v2), [Zenodo enumeration v1.1](https://doi.org/10.5281/zenodo.24774415) and [MathWorld's Perforated Block Grid Graph entry](https://mathworld.wolfram.com/PerforatedBlockGridGraph.html) (which cites structural v1). The current editorial revision retains the exact accepted formal source at commit cabdbc328e46c900f06a00e36a57b3af6643fc3f; no new theorem is claimed. Cite the exact paper version, not a prior DOI for new bytes.

## Mathematical results

The three papers answer questions about related graph families, with distinct adjacency in the king graph.

| Subject | Main mathematical results |
|---|---|
| Structural domination | General incidence bounds; exact minima on full rectangles w,h ≥ 3: 2wh+1 when the dimensions differ by at most one and 2wh+2 otherwise; staircase criterion for complete frames with unique diagonal extrema; exact arbitrary-mask row-transfer algorithm; unbounded additive gap on connected complete-frame graphs of fixed coarse width. |
| Minimum dominating-set enumeration | Exact independent counts 8m−12 for m×m and 4m−4 for m×(m+1), m ≥ 3; eventual stabilization on narrow strips; exponential lower bound on ordinary minimum-set counts at coarse width four (h ≥ 8). |
| Periodic perforated king graphs | Both minima equal h+1 on the stated three-column periodic graph; exactly max(2,h) optimal subsets, all independent. |

For the complete hypotheses, statements and proofs see the articles above. The known Sierpinski carpet formula is the historical starting point, not a new priority claim. Finite examples, auxiliary bounds and limitations are identified within the papers.

Individual article records: [Structural domination](publication/structural.md), [Minimum-set enumeration](publication/enumeration.md), [Periodic king graph](publication/king.md). Each includes the abstract, citation information and reproducibility links.

The [formal statement index](publication/FORMAL-STATEMENT-INDEX.md) and [verification supplement](publication/VERIFICATION-SUPPLEMENT.md) give the exact declaration names and verification scope for reproducibility. The [citation and discovery index](publication/PUBLIC-CITATION-INDEX.md) connects mathematical questions to the papers.

## Reproduce the finite mathematics without Lean

From the repository root, run python publication/reader-replay.py (Python 3.10+, standard library only) for the eight-block exact minima/counts, all seven strip fixed-point identities and explicit frame/residual witnesses. Run python publication/reader-rup.py --manifest to reconstruct the three exact CNFs and compare their hashes; omit --manifest to replay the frozen RUP refutations (potentially several minutes). --case 1, --case 2, or --case 3 selects a refutation. Do not run these assertion-based checks with -O. These finite reference checks complement the analytic arguments and formal proof; they are not a fresh universal kernel replay.

## Reproduce the formal snapshot

Lean 4.36.0; Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the committed Lake manifest. The exact independently specified module is [ChallengeAll.lean](ChallengeAll.lean); its proof holes are intentional. The proved counterpart is [SolutionAll.lean](SolutionAll.lean), which imports no Challenge. [comparator.json](comparator.json) selects the exact target names. [source-lock.json](source-lock.json) records the 369 files in the exact accepted dependency closure. Retained individual statement and combined-proof modules use the module system.

In a clean environment with the pinned toolchain and dependencies, run the toolchain's Lake Comparator from the root:

    lake comparator --config comparator.json

The separate unified proof-export release asset contains the already accepted exports and their exact source lock. After extracting it to a separate directory, the same pinned Comparator supports the exact-export route (replace `EXPORT_DIR` with that directory):

    lake comparator --config comparator.json --challenge-from-export EXPORT_DIR/challenge.ndjson --solution-from-export EXPORT_DIR/solution.ndjson

Proof-export asset (published version): `unified-proof-exports-v1.1.0-candidate.zip`, SHA-256 `902e038d2ff024101d737153626f0274b144cde5fd7b154fba94d0e24306e019`. It is a separate release artifact, not committed to the source tree. Fresh full replay can take substantial time and memory; the recorded local acceptance is reused only for exact matching inputs. The [Palomar documentation](https://palomar-registry.org/how-to-submit) explains independent replay. The solution export was checked by Lean/NanoDa, Con-Leche, Con-Ron and Lean4Lean on 2 December 2026; the supplement records exact input identity and limits. Neither a local acceptance nor this metadata is a claim of Palomar registration or human peer review.

## Attribution and license

[Author](AUTHOR.md), [licenses](LICENSING.md), [third-party notices](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff). Original code and Lean source: Apache-2.0; original manuscript text: CC BY 4.0 to the extent rights are held. Upstream attribution retained. The public preprints and their original versions must be cited accurately.
