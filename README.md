# Domination and Enumeration in Perforated Block Grids

**Timur Bakhodirkhodzhaev** · [ORCID](https://orcid.org/0009-0009-0068-8582) · [DOI](https://doi.org/10.5281/zenodo.24794960)

8 December 2026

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

## Evidence and citation

The [formal statement index](publication/FORMAL-STATEMENT-INDEX.md) maps the 11 article theorems to the applicable formal targets. The 17 configured targets also include the known baseline and auxiliary statements. Analytic arguments, finite certificates and formal verification are distinct forms of evidence. The [verification supplement](publication/VERIFICATION-SUPPLEMENT.md), [formal dependency index](publication/FORMAL-DEPENDENCY-INDEX.md) and [finite census](publication/census/README.md) provide the underlying reproducibility materials.

The immutable proof snapshot is available in the [repository release v3](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3). The mathematical statements and formal source snapshot are unchanged; the revised paper is identified by the DOI above. The version history is recorded in the [citation index](publication/PUBLIC-CITATION-INDEX.md#version-history).

This work was carried out with substantial assistance from GPT-6.2.

## Reproduce the finite mathematics without Lean

From the repository root, run python publication/reader-replay.py (Python 3.10+, standard library only) for the eight-block exact minima/counts, all seven strip fixed-point identities and explicit frame/residual witnesses. Run python publication/reader-rup.py --manifest to reconstruct the three exact CNFs and compare their hashes; omit --manifest to replay the frozen RUP refutations (potentially several minutes). --case 1, --case 2, or --case 3 selects a refutation. Do not run these assertion-based checks with -O. These finite reference checks complement the analytic arguments and formal proof; they are not a fresh universal kernel replay.

## Reproduce the formal snapshot

Lean 4.36.0; Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the committed Lake manifest. The exact independently specified module is [ChallengeAll.lean](ChallengeAll.lean); its proof holes are intentional. The proved counterpart is [SolutionAll.lean](SolutionAll.lean), which imports no Challenge. [comparator.json](comparator.json) selects the exact target names. [source-lock.json](source-lock.json) records the 369 files in the exact accepted dependency closure. Retained individual statement and combined-proof modules use the module system.

In a clean environment with the pinned toolchain and dependencies, run the toolchain's Lake Comparator from the root:

    lake comparator --config comparator.json

The separate unified proof-export release asset contains the already accepted exports and their exact source lock. After extracting it to a separate directory, the same pinned Comparator supports the exact-export route (replace `EXPORT_DIR` with that directory):

    lake comparator --config comparator.json --challenge-from-export EXPORT_DIR/challenge.ndjson --solution-from-export EXPORT_DIR/solution.ndjson

The historical [v3 release](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3) contains the original 3 December manuscript and accepted reproducibility package: the manuscript PDF and TeX, the [source archive](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v3/domination-source-v3.zip) (433 files, including 388 Lean sources), and the [accepted proof-export archive](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v3/unified-proof-exports-v1.1.0-candidate.zip). The original export filename and bytes are preserved. All 369 locked source files, Comparator configuration and pinned toolchain match v3 exactly. Source archive SHA-256: `a3243951b3ea71b653bba3fcaffc65e82b22347dd3195c295d813eab4b53556c`; proof-export SHA-256: `902e038d2ff024101d737153626f0274b144cde5fd7b154fba94d0e24306e019`. The exports are release attachments, not committed to the source tree. Fresh full replay can take substantial time and memory; the recorded local acceptance is reused only for exact matching inputs. The [Palomar documentation](https://palomar-registry.org/how-to-submit) explains independent replay. The solution export was checked by Lean/NanoDa, Con-Leche, Con-Ron and Lean4Lean on 2 December 2026; the supplement records exact input identity and limits. Neither a local acceptance nor this metadata is a claim of Palomar registration or human peer review.

## Citation and machine-readable discovery

[Scholarly article page](https://timurautomation.github.io/mathematical-proofs/domination/) · [8 December manuscript revision](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3-manuscript-20261208).

Use [CITATION.cff](CITATION.cff) for the preferred manuscript citation and [CodeMeta](codemeta.json) for research-software metadata. Author: [ORCID 0009-0009-0068-8582](https://orcid.org/0009-0009-0068-8582). The existing public research release is [v3](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v3). For checked formal targets and reproducibility scope see the [maintainer verification summary](publication/verification-summary.json) and [verification supplement](publication/VERIFICATION-SUPPLEMENT.md). The summary is not a signed build attestation or independent peer review. Earlier DOI records identify earlier manuscripts; cite the exact work used.

## Attribution and license

[Author](AUTHOR.md), [licenses](LICENSING.md), [third-party notices](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff). Original code and Lean source: Apache-2.0; original manuscript text: CC BY 4.0 to the extent rights are held. Upstream attribution retained. The public preprints and their original versions must be cited accurately.
