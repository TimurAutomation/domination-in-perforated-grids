# Domination and Enumeration in Perforated Block Grids

Research by Timur Bakhodirkhodzhaev. This work was carried out with substantial assistance from GPT-6.2.

A coarse lattice cell is replaced by the eight boundary points of a disjoint 3-by-3 block. Ordinary adjacency is Manhattan distance one; the king-strip section uses Chebyshev distance one. The original Sierpinski-carpet formula (OEIS A291775) is already known; the subject here is the extension family.

## Article and results

**[Domination and Enumeration in Perforated Block Grids](publication/unified/article.pdf)** · [Source (TeX)](publication/unified/article.tex) · [BibTeX](publication/unified/citation.bib)

| Mathematical question | Main result |
|---|---|
| Domination of full coarse rectangles | For w,h ≥ 3, both minima are 2wh+1 if the dimensions differ by at most one, and 2wh+2 otherwise. |
| Framed and arbitrary masks | Incidence bounds, an exact staircase criterion under unique diagonal extrema, and an exact row-transfer recurrence for minima and counts. |
| Separation of domination parameters | Connected complete-frame graphs of fixed coarse width 11 can have an unbounded additive gap between independent and ordinary domination. |
| Counting minimum sets | Exact independent counts for squares and adjacent-dimension rectangles; stabilization in narrow strips and an exponential lower bound on ordinary optimum counts at width four. |
| Periodic king graph | For h ≥ 1 in the specified three-column strip of height 3h, both minima are h+1 and both optimum counts are max(2,h). |

The [mathematical result index](publication/PUBLIC-CITATION-INDEX.md) gives exact hypotheses and theorem locations. See the [formal statement index](publication/FORMAL-STATEMENT-INDEX.md) and [verification supplement](publication/VERIFICATION-SUPPLEMENT.md) for proof correspondence and verification scope. The original carpet formula is the baseline; no exclusive priority is claimed.

Earlier papers and their scholarly identifiers remain in the [citation index](publication/PUBLIC-CITATION-INDEX.md#earlier-publications). Cite the exact work used.

## Reproduce the finite mathematics without Lean

From the repository root, run python publication/reader-replay.py (Python 3.10+, standard library only) for the eight-block exact minima/counts, all seven strip fixed-point identities and explicit frame/residual witnesses. Run python publication/reader-rup.py --manifest to reconstruct the three exact CNFs and compare their hashes; omit --manifest to replay the frozen RUP refutations (potentially several minutes). --case 1, --case 2, or --case 3 selects a refutation. Do not run these assertion-based checks with -O. These finite reference checks complement the analytic arguments and formal proof; they are not a fresh universal kernel replay.

## Reproduce the formal snapshot

Lean 4.36.0; Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the committed Lake manifest. The exact independently specified module is [ChallengeAll.lean](ChallengeAll.lean); its proof holes are intentional. The proved counterpart is [SolutionAll.lean](SolutionAll.lean), which imports no Challenge. [comparator.json](comparator.json) selects the exact target names. [source-lock.json](source-lock.json) records the 369 files in the exact accepted dependency closure. Retained individual statement and combined-proof modules use the module system.

In a clean environment with the pinned toolchain and dependencies, run the toolchain's Lake Comparator from the root:

    lake comparator --config comparator.json

The separate unified proof-export release asset contains the already accepted exports and their exact source lock. After extracting it to a separate directory, the same pinned Comparator supports the exact-export route (replace `EXPORT_DIR` with that directory):

    lake comparator --config comparator.json --challenge-from-export EXPORT_DIR/challenge.ndjson --solution-from-export EXPORT_DIR/solution.ndjson

The [v3 release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3) contains the complete reproducibility package: the manuscript PDF and TeX, the [source archive](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v3/domination-source-v3.zip) (433 files, including 388 Lean sources), and the [accepted proof-export archive](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v3/unified-proof-exports-v1.1.0-candidate.zip). The original export filename and bytes are preserved. All 369 locked source files, Comparator configuration and pinned toolchain match v3 exactly. Source archive SHA-256: `a3243951b3ea71b653bba3fcaffc65e82b22347dd3195c295d813eab4b53556c`; proof-export SHA-256: `902e038d2ff024101d737153626f0274b144cde5fd7b154fba94d0e24306e019`. The exports are release attachments, not committed to the source tree. Fresh full replay can take substantial time and memory; the recorded local acceptance is reused only for exact matching inputs. The [Palomar documentation](https://palomar-registry.org/how-to-submit) explains independent replay. The solution export was checked by Lean/NanoDa, Con-Leche, Con-Ron and Lean4Lean on 2 December 2026; the supplement records exact input identity and limits. Neither a local acceptance nor this metadata is a claim of Palomar registration or human peer review.

## Attribution and license

[Author](AUTHOR.md), [licenses](LICENSING.md), [third-party notices](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff). Original code and Lean source: Apache-2.0; original manuscript text: CC BY 4.0 to the extent rights are held. Upstream attribution retained. The public preprints and their original versions must be cited accurately.
