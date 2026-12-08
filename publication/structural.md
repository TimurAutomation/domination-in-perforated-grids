# Domination in perforated block grids: structural extensions of the Sierpinski carpet graph (OEIS A291775)

> Historical manuscript, superseded by the [consolidated article](unified/article.pdf). The original text and date below are retained for version history; cite the exact historical work if used.

Timur Bakhodirkhodzhaev — 2026; manuscript revision 3 December 2026.

[PDF](structural-paper.pdf) · [TeX](structural-paper.tex) · [Metadata](article-metadata.json)

## Abstract

We study domination and independent domination of perforated block grid graphs, finite induced square-lattice graphs obtained by replacing each occupied coarse cell with the boundary of a $3$-by-$3$ block. The finite Sierpinski carpet graph (OEIS A291775) is a special case. For a mask of $B$ blocks we give a lower bound $2B$, constructive upper bounds, and stronger bounds under a complete-frame condition. On full coarse rectangles $w,h\ge3$, both domination numbers are $2wh+1$ if $|w-h|\le1$ and $2wh+2$ otherwise. A staircase criterion distinguishes $2B+1$ from $2B+2$ for complete frames with a unique source and sink in each diagonal orientation. Exact row-transfer dynamic programming computes both minima and counts their minimizing subsets for arbitrary finite masks. A connected complete-frame family of coarse width 11, indexed by $n\ge1$, has additive gap $i-\gamma\ge\lceil n/2\rceil-2$. The proofs combine incidence counting, local rigidity and finite certificates.

**Keywords:** domination number, independent domination number, lower independence number, perforated block grid graph, Sierpinski carpet graph, induced square lattice graph, staircase criterion, row-transfer dynamic programming, domination gap.

**MSC 2020:** 05C69.

## Citation and reproducibility

Cite: Bakhodirkhodzhaev, Timur (2026). *Domination in perforated block grids: structural extensions of the Sierpinski carpet graph (OEIS A291775)*. Use the exact release or immutable commit of the paper you cite. Earlier public record: [Hexagon v2](https://hexagonmath.org/2612.00045v2); [MathWorld entry](https://mathworld.wolfram.com/PerforatedBlockGridGraph.html) cites v1.

[Exact formal statements](../ChallengeAll.lean) · [Proof root](../SolutionAll.lean) · [Statement-to-result index](FORMAL-STATEMENT-INDEX.md) · [Verification supplement](VERIFICATION-SUPPLEMENT.md).
