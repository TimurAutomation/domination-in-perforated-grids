# Exact domination of rectangular perforated block grids

This is a Palomar-format source snapshot of one result from
[Domination in perforated block grids](https://github.com/TimurAutomation/domination-in-perforated-grids/tree/v1.0.0).
The main repository and its original verified release are unchanged.

## Mathematical statement

For a complete rectangular mask H of integer sites of width w and height h,
replace each site by a disjoint 3-by-3 block with the centre removed.
The vertices are the eight occupied cells of each block; two vertices are
adjacent precisely when their cells share a side. A dominating set is a
subset of vertices meeting every closed neighbourhood. An independent
dominating set is also pairwise nonadjacent.

For every w,h >= 3, both minimum cardinalities equal 2wh+1 if the dimensions
differ by at most one, and 2wh+2 otherwise. The result gives a sharp
aspect-ratio dichotomy for this family rather than just a bound for one
fractal carpet. The formal statement quantifies over all finite masks with
the complete rectangular boundary and interior, proves a lower bound on
every dominating set, and supplies a matching independent witness.

The precise statement is in ChallengeRect.lean, with Mathlib-only imports;
SolutionRect.lean is the proof entrypoint. The seven source modules are the
complete transitive local dependency closure. comparator.json selects
M11RectSpec.main and permits only propext, Classical.choice and Quot.sound.

## Reproduction

Lean 4.36.0 and the exact Mathlib revision in lake-manifest.json are pinned.

    lake build
    lake comparator --config comparator.json

The original finite carpet conjecture in OEIS A291775 is already publicly
solved; the selected theorem concerns the rectangular extension. GPT-6.2
substantially assisted the arguments and formalization. No independent
human peer review or priority over all prior literature is claimed.
