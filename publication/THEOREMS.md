# Theorems and formal evidence

The formal specification, proof and comparison configuration are linked for each mathematical result. Read the corresponding detailed argument first.

| Mathematical result | Detailed argument | Statement | Proof | Verification configuration |
|---|---|---|---|---|
| Original finite carpet (known) | [Argument](MANUSCRIPT.md) | [Lean](../Challenge.lean) | [Lean](../Solution.lean) | [JSON](../verification/comparator.json) |
| Additional exact frame / frontier results | [Argument](general-bounds.md) | [Lean](../ChallengeFrontier.lean) | [Lean](../SolutionFrontier.lean) | [JSON](../verification/comparator-frontier.json) |
| General bounds and exact framed families | [Argument](general-bounds.md) | [Lean](../ChallengeGeneral.lean) | [Lean](../SolutionGeneral.lean) | [JSON](../verification/comparator-general.json) |
| Rectangular aspect-ratio dichotomy | [Argument](rectangular-domination.md) | [Lean](../ChallengeRect.lean) | [Lean](../SolutionRect.lean) | [JSON](../verification/comparator-rect.json) |
| Staircase recognition | [Argument](framed-mask-recognition.md) | [Lean](../ChallengeMask.lean) | [Lean](../SolutionMask.lean) | [JSON](../verification/comparator-mask.json) |
| Independent minimum-set enumeration | [Argument](near-square-counts.md) | [Lean](../ChallengeCount.lean) | [Lean](../SolutionCount.lean) | [JSON](../verification/comparator-count.json) |
| Stabilized width-three counts | [Argument](width-three-counts.md) | [Lean](../ChallengeStripE.lean) | [Lean](../SolutionStripE.lean) | [JSON](../verification/comparator-strip-e.json) |
| Connected width-11 unbounded gap | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeConnectedFrame.lean) | [Lean](../SolutionConnectedFrame.lean) | [JSON](../verification/comparator-connected-frame.json) |
| Combined count and family | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeFRemaining.lean) | [Lean](../SolutionFRemaining.lean) | [JSON](../verification/comparator-f-remaining.json) |
| Full-frame finite gap | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeFrameGap.lean) | [Lean](../SolutionFrameGap.lean) | [JSON](../verification/comparator-frame-gap.json) |
| Separated family | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeMaskFamily.lean) | [Lean](../SolutionMaskFamily.lean) | [JSON](../verification/comparator-mask-family.json) |
| Finite ordinary/independent separation | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeMaskGap.lean) | [Lean](../SolutionMaskGap.lean) | [JSON](../verification/comparator-mask-gap.json) |
| Optimal-set counts in gap example | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeMaskGapCount.lean) | [Lean](../SolutionMaskGapCount.lean) | [JSON](../verification/comparator-mask-gap-count.json) |
| Exact mask transfer algorithm | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeMaskTransfer.lean) | [Lean](../SolutionMaskTransfer.lean) | [JSON](../verification/comparator-mask-transfer.json) |
| Residual criterion | [Argument](arbitrary-masks-and-separation.md) | [Lean](../ChallengeResidual.lean) | [Lean](../SolutionResidual.lean) | [JSON](../verification/comparator-residual.json) |
| Width-one and width-two counts | [Argument](strip-counts-and-growth.md) | [Lean](../ChallengeStripG.lean) | [Lean](../SolutionStripG.lean) | [JSON](../verification/comparator-strip-g.json) |
| Width-four counts and ordinary growth | [Argument](strip-counts-and-growth.md) | [Lean](../ChallengeStripG4.lean) | [Lean](../SolutionStripG4.lean) | [JSON](../verification/comparator-strip-g4.json) |
| Periodic perforated king strip | [Argument](periodic-king-strips.md) | [Lean](../ChallengeKing.lean) | [Lean](../SolutionKing.lean) | [JSON](../verification/comparator-king.json) |

The width-three enumeration has a composite kernel receipt. The optimum-count and separated-family results have positive acceptance in the combined comparison packet. The original carpet theorem is a known baseline, not a new priority claim.

[Verification ledger](VERIFICATION.md) · [Exact declaration metadata](theorem-index.json) · [Reproduction](../verification/REPRODUCE.md)
