# Domination bounds for perforated block grids and exact framed families

**Timur Bakhodirkhodzhaev**

This work was carried out with the assistance of GPT-6.2.

## Abstract
For a finite subset H of the integer lattice, replace each point by a disjoint 3-by-3 ring of eight vertices and take the induced nearest-neighbor graph G(H). If B=|H|, its domination number is at least 2B; an independent dominating set of size 2B plus the number of monotone sources and sinks exists. A complete rectangular outer frame gives the sharper lower bound 2B+1. If each pair of opposite extreme corners contains a missing inward diagonal block and there are just two monotone extrema in one diagonal orientation, both domination numbers equal 2B+2. No self-similarity assumption is needed. The exact framed theorem has been checked by Lean and two kernel implementations.

## Graph and notation
Let T={(u,v): u,v in {0,1,2}, (u,v)!=(1,1)}. Vertices are (3a+u,3b+v) for (a,b) in H and (u,v) in T. Edges join distinct vertices at Manhattan distance one. Thus |V|=8B. Write gamma for domination number, i for independent domination number. Adjacent coarse blocks share no vertices; there are three fine edges across an interface. This is not a Sierpinski product graph or a truncated-square tiling. A port is a side midpoint of a ring. Let s and t count coarse points without west/north predecessors and east/south successors respectively. Reflect the second coordinate to define s',t'.

## Theorem 1
2B <= gamma <= i <= 2B+min(s+t,s'+t').

Each fine vertex covers at most two ports. There are 4B ports; this proves the lower bound. Select NE and SW fine corners in each block. They dominate all ports and themselves. Add NW of blocks without predecessors and SE of blocks without successors. Any other unselected NW or SE is dominated by a selected corner of a neighboring predecessor or successor. These additions are independent: their potentially adjacent external vertices are in the absent blocks, and their internal neighbors are unselected. Base corners are independent by their coordinate sum modulo three. Added NW and SE cannot be adjacent (different residues in both coordinates), nor can two of one type. Reflection gives the second orientation. This construction extends the diagonal construction attributed to Allan Bickle in OEIS A291775 (2024).

## Theorem 2
Assume w,h>=3, H is contained in the w-by-h coarse rectangle and contains its entire boundary. A corner is blocked if its diagonally inward neighbor is missing. Then gamma>=2B+1. If each pair of opposite corners contains a blocked corner, gamma>=2B+2. If in addition min(s+t,s'+t')=2, gamma=i=2B+2.

For a dominating set D, let c(p)=|N[p] intersect D| for a port p. Put E=sum_p(c(p)-1) and A equal to the number of selected ports whose opposing port is absent from the graph, equivalently sum over q in D of (2-|N[q] intersect P|), where P is the port set. Every other selected vertex has exactly two port incidences. Consequently 2|D|-4B=A+E.

At the top boundary a witness is either a selected exterior port on that side (including the two perpendicular ports next to the extreme corners), or a port with c(p)>=2 at a top midpoint or immediately below a seam between top blocks. If there is no witness, exactly one top corner per block is selected. The first block selects its left corner, the last its right corner, since the extreme fine corners have no other available dominator. At a consecutive left-to-right change, neither facing corner is selected, so their two facing ports immediately below must both be selected, causing surplus. This is impossible. Reflect/transpose to obtain witnesses for all four sides.

A deficit can witness at most two sides, only at a corner, and the four surplus-support sets are disjoint (top/bottom seam strips y=1 or 3h-2, x in [2,3w-3] and x not congruent 1 modulo 3; left/right transpose; exterior midpoint sets separate). Thus 4<=2A+E. In particular A+E is a positive even integer. If |D|<=2B+1 then A=2,E=0, with exactly two opposite exterior corner deficits. Normalize a blocked deficient corner to the origin with selected west port. Write z_N,z_E,z_S,z_W for the total selection on each port/opposite-port pair, zero for absent opposing endpoints. The four port equations c(p)=1 give z_N+z_S=z_E+z_W. At the origin z_W=1,z_N=0 hence z_S=1,z_E=0. In the block below, z_N=1 but west and east face absent blocks. Selecting either port would create a third deficit. Thus z_W=z_E=0, impossible. The upper bound follows from Theorem 1.

## Examples and limitations
For w=2r+1,h=2s+1, r,s>=2, remove any subset of interior odd-odd points containing (1,1),(w-2,1). The boundary is full; two holes cannot be the two diagonal predecessors or successors of the same point. Therefore s=t=s'=t'=1 and the theorem gives gamma=i=2B+2 for all 2^(rs-2) such masks before quotienting symmetries. This family is nonrecursive. Removing the blocked-corner premise fails for a full 3-by-3 coarse rectangle (gamma=19, not 20); removing the extrema premise fails for a 5-by-5 frame plus an isolated central block (gamma=37, not 36). We make no universal exact claim for all H.

## Verification and related work
The exact theorem is [formal target](THEOREMS.md) in ChallengeGeneral/SolutionGeneral, supported by Geometry.lean and Generalization.lean. Lean 4.36.0, mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842; only propext, Classical.choice, Quot.sound. Comparator and NanoDa/default Lean kernel accepted. The general proof is independent of finite solver results; finite original-graph regressions corroborate it. See [verification](VERIFICATION.md) for the exact target and its receipt.

Primary attribution: A. Bickle, OEIS A291775 (2024), https://oeis.org/A291775. Concurrent exact special-case proof: https://github.com/lefttosolve2/open-math-agents/pull/77207. Related: Goncalves et al., The Domination Number of Grids, DOI 10.1137/11082574 (ordinary Cartesian grids); Henning et al., The Sierpinski Domination Number, DOI 10.26493/1855-3974.2892.f07 (single-edge product construction); Cervantes/Harris, DOI 10.1007/s40687-026-00623-0 (different octagonal tiling). See [related work](../PRIOR-ART-REVIEW.md) for the literature comparison and its limitations.
