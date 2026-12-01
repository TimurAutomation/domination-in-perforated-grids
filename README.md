# Domination and enumeration in perforated grids

**Timur Bakhodirkhodzhaev**

Research on domination and independent domination in perforated square-grid graphs, motivated by the finite Sierpinski carpet graph ([OEIS A291775](https://oeis.org/A291775)). The original carpet problem is already solved; this work studies its extensions.

## Papers

| Paper | Main results | Read |
|---|---|---|
| Domination in perforated block grids | Exact rectangular minima, recognition criteria for framed masks, an exact algorithm, and a connected width-11 family with an unbounded gap between independent and ordinary domination. | [PDF](publication/structural-paper.pdf) · [TeX](publication/structural-paper.tex) |
| Counting minimum dominating sets in perforated grids | Exact near-square counts, stabilization on narrow strips, and exponential growth at width four. | [PDF](publication/enumeration-paper.pdf) · [TeX](publication/enumeration-paper.tex) |
| Domination and minimum dominating-set counts in a periodic perforated king graph | Both domination minima equal the strip height parameter plus one; exact optimum multiplicities. | [PDF](publication/king-paper.pdf) · [TeX](publication/king-paper.tex) |

[Detailed mathematical proofs](publication/README.md) · [Combined manuscript](publication/MANUSCRIPT.md) · [Related literature](PRIOR-ART-REVIEW.md)

## Formal proofs and reproducibility

The main theorem statements are accompanied by Lean proofs and recorded independent kernel checks. See [the theorem index](publication/THEOREMS.md), [verification ledger](publication/VERIFICATION.md), and [reproduction instructions](verification/REPRODUCE.md). [Download the original proof exports (233 MB)](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v1.0.0/proof-exports.zip) for independent kernel replay. These are not a claim of human peer review.

## Authorship and licenses

This work was carried out with the assistance of GPT-6.2. Original code and Lean sources: Apache-2.0. Original manuscript text: CC BY 4.0, subject to third-party rights. [Licensing](LICENSING.md) · [Third-party notices](THIRD-PARTY-NOTICES.md).
