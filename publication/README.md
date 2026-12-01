# Research results

[Consolidated overview](MANUSCRIPT.md) · [Exact Lean theorem index](THEOREMS.md) · [Verification](VERIFICATION.md)

The original problem is the domination number of the finite Sierpiński carpet graph ([OEIS A291775](https://oeis.org/A291775)). Its known solution is a baseline. The extensions share a common graph construction and formal proof library, except that the king-strip result changes the adjacency rule.

## Structural domination of perforated block grids

[Paper PDF](structural-paper.pdf) · [TeX](structural-paper.tex)

| Detailed proof | Main result |
|---|---|
| [General bounds and exact framed families](general-bounds.md) | Lower 2B, constructive independent upper bound; sharper frame bounds |
| [Full rectangular grids](rectangular-domination.md) | Exact aspect-ratio dichotomy: 2wh+1 or 2wh+2 |
| [Staircase recognition in framed masks](framed-mask-recognition.md) | Exact minimum under unique diagonal extrema |
| [Arbitrary masks and separation](arbitrary-masks-and-separation.md) | Exact algorithm; 19 versus 20, framed 74 versus 75, connected unbounded gap at coarse width 11 |

## Enumeration of minimum dominating sets

[Paper PDF](enumeration-paper.pdf) · [TeX](enumeration-paper.tex)

| Detailed proof | Main result |
|---|---|
| [Independent optima in near-square rectangles](near-square-counts.md) | Counts 8m-12 and 4m-4 |
| [Width-three strips](width-three-counts.md) | Stabilized ordinary 7098 and independent 1152 counts |
| [Widths one, two and four](strip-counts-and-growth.md) | Stabilized counts 98, 18, 992, 128 and 4608; exponential ordinary growth at width four |

## Periodic perforated king graphs

[Paper PDF](king-paper.pdf) · [TeX](king-paper.tex)

[Domination and enumeration in a periodic perforated king strip](periodic-king-strips.md): gamma=i=h+1; exactly max(2,h) minimum sets, all independent. This is a separate adjacency model, not a theorem about ordinary nearest-neighbor carpet graphs.

All main theorem targets were accepted by Lean and NanoDa and the exported default kernel. The width-three enumeration has a composite acceptance record; see the [verification record](VERIFICATION.md). Finite censuses and analytic corollaries have separate stated evidence levels.
