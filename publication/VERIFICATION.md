# Verification of the mathematical results

Lean 4.36.0; mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Verification completed on 30 November 2026 for the main theorem statements.

| Result | Lean | NanoDa | Exported Lean kernel | Comparator |
|---|---|---|---|---|
| Original carpet | Pass | Pass | Pass | Pass |
| Exact framed bound | Pass | Pass | Pass | Pass |
| Rectangles | Pass | Pass | Pass | Pass |
| Staircase criterion | Pass | Pass | Pass | Pass |
| Independent counts | Pass | Pass | Pass | Pass |
| Width-three counts (7098 and 1152) | Pass | Pass | Pass | Composite record¹ |
| Residual criterion, exact algorithm, finite gaps and separated family | Pass | Pass | Pass | Pass |
| Connected unbounded gap | Pass | Pass | Pass | Pass |
| Strip counts and growth | Pass | Pass | Pass | Pass |
| King strip | Pass | Pass | Pass | Pass |

The table covers the named main theorem targets. Auxiliary analytic corollaries and finite censuses are identified separately in [the manuscript](MANUSCRIPT.md). Machine verification is not peer review.

¹ **Width-three enumeration.** Statement equivalence and allowed axioms were checked before NanoDa accepted the exported proof. The stock Lean Checker subsequently accepted the same unchanged export and the runner wrote a verified composite receipt. The outer script reported a read error after printing its success marker. Thus both kernels accepted, but no single uninterrupted Comparator exit-zero receipt is claimed.

Width-three verification: [export hashes](../verification/strip-e-export.sha256), [composite hashes](../verification/strip-e-composite-receipt.sha256), [NanoDa](../verification/strip-e-check.log), [Lean Checker](../verification/strip-e-default-replay.log), [incorrect target](../verification/strip-e-wrong.log), [admitted proof](../verification/strip-e-admitted.log).

**Connected separation.** The final connected-family proof passed the complete Comparator invocation (exit 0). Both deliberately invalid targets were rejected. The source and export hashes match. [Positive log](../verification/connected-frame-check.log), [export manifest](../verification/connected-frame-export.sha256), [incorrect target](../verification/connected-frame-wrong.log), [admitted proof](../verification/connected-frame-admitted.log).

For the remaining theorem targets, see the [technical matrix](../verification/VERIFICATION-MATRIX-2026-11-30.md) and [receipt index](../verification/RECEIPT.md). The general-bound and rectangle results have shared and finite adversarial evidence; separate target-specific negative receipts have not been established here.

Clean project-source reproduction completed on 1 December 2026: 386/386 modules, exit 0, with a subsequent full source/dependency/object hash validation. See [clean-build record](../verification/CLEAN-BUILD.md) and [receipt](../verification/CLEAN-BUILD-RECEIPT.json). This does not replace the earlier Comparator evidence or constitute peer review. The manuscripts and proof sources were first publicly released on 1 December 2026. The current repository preserves the same checked Lean source bytes ([v1.0.0](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/tag/v1.0.0)). This is not human peer review or a guarantee of priority. The [original proof-export archive](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v1.0.0/proof-exports.zip) is available as a release asset. All 65 exported files and the ZIP digest were revalidated; this archive check does not constitute a fresh kernel run. See [theorem index](THEOREMS.md) for all 18 exact configurations.
