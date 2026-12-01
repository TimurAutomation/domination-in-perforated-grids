# Related work and novelty review

Reviewed on 30 November 2026. A bounded source search is not proof of global novelty.

## Original theorem

Allan Bickle, OEIS A291775 (10 August 2024), conjectured the finite carpet formula and described an independent dominating set: https://oeis.org/A291775 . The original theorem is now publicly solved, not a discovery claimed here. The Is It Solved? article IIS:2611.00403, submitted 29 November 2026, has an accepted indexed record: https://isitsolved.com/journal/2611.00403/the-domination-number-of-the-finite-sierpinski-carpet-graph . The prior research reviewed its full TeX and Lean receipt; the port-balance and outer-side arguments overlap. The journal index and Lean tag still list the result. A fresh direct article fetch was unavailable. The Left to Solve merged original-case proof is https://github.com/lefttosolve2/open-math-agents/pull/77207 (prior review identified head d159aff4969d46fd343e195c984fdb85f5793c40). This review does not assert independent priority over either proof.

## Comparisons

| Related source | Relation to our theorem |
|---|---|
| Gonçalves et al., The domination number of grids, DOI 10.1137/11082574 | Full unperforated Cartesian grid, different vertices. |
| Crevals and Östergård, Independent domination of grids, DOI 10.1016/j.disc.2015.02.015 | Exact independent domination and fixed-width DP on full grids; not our deleted-center geometry or optimal-set counts. |
| Mertens, Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph, JIS 27 (2024), 24.7.6, https://arxiv.org/abs/2408.08053 | Counting and transfer techniques for full graphs; H is a particular periodically deleted-center strip. |
| Mihajlov Carević, Domination number on an octagonal chain and an octagonal grid, DOI 10.3842/umzh.v76i12.7995 | Shared-vertex octagons, unlike disjoint rings with three cross-interface edges. |
| Sierpiński product graph domination, DOI 10.26493/1855-3974.2892.f07 | Different inter-copy adjacency. |
| Hexagon, Integer {2}-domination on five-row cylinders, https://hexagonmath.org/2611.01344v1 | Recent fixed-width result, different domination objective and graph. |
| Hexagon, domination of 48×48 queen graphs, https://hexagonmath.org/2611.00974v1 | Different adjacency and theorem; not evidence of novelty for arbitrary domination gaps. |

## Claim-by-claim outcome

The original conjecture is known. A extends its port method to arbitrary masks and framed conditions; B and C are related (B is a special case). D counts actual independent optima, E and G count ordinary/independent minima on specified perforated strips. F establishes explicit finite gaps and a connected complete-frame fixed-width family with unbounded difference; disjoint-copy additivity and the generic exact algorithm are established types of methods. H addresses one particular king graph. The mathematical claims are described precisely in the manuscript.

Fresh search queries used combinations of “Sierpiński carpet”, “perforated block grids”, “independent domination”, “staircase”, “fixed width”, exact counts 7098/1152/4608 and connected gaps; public indexes, arXiv, OEIS, Hexagon (MSC 05C69), Palomar and Is It Solved? were screened. No matching extension theorem was identified in the returned material. This is a bounded indexed search; some direct pages and subscription sources were unavailable, and the comparison literature was not exhaustively reviewed in full text. The new paper must make scoped mathematical claims, not a universal priority claim.
