# Domination and Enumeration in Perforated Block Grids

**Timur Bakhodirkhodzhaev** · [ORCID](https://orcid.org/0009-0009-0068-8582) · [DOI](https://doi.org/10.5281/zenodo.25166348) · [Research page](https://timurautomation.github.io/mathematical-proofs/domination/) · [Release v4.0.1](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v4.0.1)

Version 4.0.1 · 13 December 2026

This work studies domination, independent domination and the number of minimum dominating sets in finite perforated block grids. Each occupied coarse cell is replaced by an eight-vertex ring. The original Sierpinski-carpet formula (OEIS A291775) is a known baseline; the contribution concerns its extension to broader graph families.

![Two adjacent coarse cells expanded to two eight-vertex cycles with three interface edges](publication/block-interface.svg)

*The graph construction (Figure 1 in the article). Dots are vertices, not a selected dominating set; the centers are absent.*

## Read the paper

- **[English article (PDF)](publication/unified/article.pdf)** · [TeX source](publication/unified/article.tex)
- **[Русский перевод (PDF)](publication/ru/article.ru.pdf)** · [TeX](publication/ru/article.ru.tex)
- [Theorem index and proof routes](publication/PUBLIC-CITATION-INDEX.md)

### Abstract and theorem statements in other languages

[English](publication/readers/README.en.md) · [Русский](publication/readers/README.ru.md) · [Español](publication/readers/README.es.md) · [日本語](publication/readers/README.ja.md) · [简体中文](publication/readers/README.zh-Hans.md) · [繁體中文](publication/readers/README.zh-Hant.md)

Each reader contains the abstract, definitions and all eleven theorem statements, with links to the current full article and relevant proof sources. Only English and Russian are full manuscripts. The three earlier narrower manuscripts are historical; their exact public versions are linked in [article metadata](publication/article-metadata.json) and are not duplicated in the current source archive. 

## Main results

| Question | Result |
|---|---|
| Full coarse rectangles | For w,h ≥ 3, both domination minima equal 2wh+1 when the dimensions differ by at most one, and 2wh+2 otherwise. |
| Framed and arbitrary masks | Incidence bounds, an exact staircase criterion under unique diagonal extrema, and an exact row-transfer recurrence for minima and counts. |
| Separation | Connected complete-frame graphs of fixed coarse width 11 can have an unbounded additive gap. |
| Counting minimum sets | Exact independent counts for squares and adjacent-dimension rectangles; stabilization in narrow strips and an exponential lower bound at width four. |
| Periodic king graph | In the specified three-column strip of height 3h, h ≥ 1, both minima are h+1 and both optimum counts are max(2,h). |

See the paper for precise hypotheses and proofs.

## Normalized proof — 11 December 2026

Version 4.0.1 (13 December 2026). Concept [DOI](https://doi.org/10.5281/zenodo.24699662); previous published version: [DOI](https://doi.org/10.5281/zenodo.25085095). [DOI](https://doi.org/10.5281/zenodo.25166348). No mathematical statement changed.

FULL_VERIFICATION_PASS: 390/390 locked Lean sources; 17 configured formal target(s); three Comparator outcomes (positive accepted, wrong statement and admitted proof rejected). The existing stock and NanoDa acceptance is reused without a new replay. The challenge/control holes are intentional and are not dependencies of the proved entry point.

- Proof: [SolutionAll.lean](SolutionAll.lean)
- Independent specification: [ChallengeAll.lean](ChallengeAll.lean)
- Configuration: [verification/comparator.json](verification/comparator.json)
- [Exact source lock](source-lock.json)
- [Verification receipt and export manifest](publication/verification-summary.json)
- Companion archive: [Proof exports](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v4.0.1/Domination-Proof-Exports-v4.zip) (SHA-256 9c51906fd082db0ab847762d3818d29f05d28412057894ca6cfcefbea1e9df29).

Publication metadata updated for version 4.0.1; the exact accepted Lean source lock and Comparator configurations remain unchanged. Historical independent-kernel and dependency-graph results are not newly claimed for this packet.

The [formal statement index](publication/FORMAL-STATEMENT-INDEX.md) gives the mathematical content and hypotheses of all 17 compared targets and their correspondence to the 11 paper theorems. In particular, Theorem 1 has no separate whole-theorem Comparator target, Theorem 2 has scoped targets, and the connected-family gap is a bound rather than exact minima. The [finite census](publication/census/README.md) is distinct evidence. This work was carried out with substantial assistance from GPT-6.2.

The accepted proof remains byte-identical to the [published v4 snapshot](https://github.com/TimurAutomation/domination-in-perforated-grids/tree/207234081d7e02f849fc1653654dab78e98ed588), its source lock, exports and DOI unchanged. Palomar verification and registration are separate and have not been obtained.

## Reproduce the finite mathematics without Lean

From the repository root, run python publication/reader-replay.py (Python 3.10+, standard library only) for the eight-block exact minima/counts, all seven strip fixed-point identities and explicit frame/residual witnesses. Run python publication/reader-rup.py --manifest to reconstruct the three exact CNFs and compare their hashes; omit --manifest to replay the frozen RUP refutations (potentially several minutes). --case 1, --case 2, or --case 3 selects a refutation. Do not run these assertion-based checks with -O. These finite reference checks complement the analytic arguments and formal proof; they are not a fresh universal kernel replay.

## Reproduce the formal snapshot

Use the pinned Lean and Mathlib environment with the current configuration and exact export archive identified above. The historical proof snapshot is retained in the public v3 release. No new replay is asserted here.

## Citation and machine-readable discovery

Use [CITATION.cff](CITATION.cff) for the preferred manuscript citation and [CodeMeta](codemeta.json) for research-software metadata. [BibTeX](publication/unified/citation.bib). Author: [ORCID](https://orcid.org/0009-0009-0068-8582). The current manuscript release is [v4.0.1](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v4.0.1); [v4](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v4) and [v3](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3) are historical. For checked formal targets and reproducibility scope see the [maintainer verification summary](publication/verification-summary.json) and [verification supplement](publication/VERIFICATION-SUPPLEMENT.md). The summary records the maintainer’s checks; signed build attestations are separate. Earlier DOI records identify earlier manuscripts; cite the exact work used.

[Source archive](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v4.0.1/Domination-Source-v4.0.1.zip) · [Zenodo](https://zenodo.org/records/25166348)

## Attribution and license

[Author](AUTHOR.md), [licenses](LICENSING.md), [third-party notices](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff). Original code and Lean source: Apache-2.0; original manuscript text: CC BY 4.0 to the extent rights are held. Upstream attribution retained. The public preprints and their original versions must be cited accurately.
