# Exact stabilization and growth for perforated strips of coarse widths one, two and four

**Timur Bakhodirkhodzhaev**

This work was carried out with the assistance of GPT-6.2.
The graph is the eight-cell block graph defined in [General bounds and exact framed families](general-bounds.md), with full coarse rectangle H=[0,w-1]×[0,h-1].

## Results (exact computer-assisted proof)
For w=1, ordinary and independent minimum sizes agree: 3 at h=1, 2h+2 at h>=2. Number of independent minima: 8,54,27 at h=1,2,3; 18 for all h>=4. Ordinary minima: 8,162,107 at h=1,2,3; 98 for all h>=4.
For w=2, ordinary and independent minimum sizes agree: 6,9,13 at h=1,2,3; 4h+2 for h>=4. Independent minima: 54,4,4,160 at h=1..4; 128 for all h>=5. Ordinary minima: 162,4,4,976,1016,1000 at h=1..6; 992 for all h>=7.

## Reproducible proof
Use Width-three optimum counts's exact row transfer. State=(chosen row mask,pending row mask); a candidate row must cover prior pending vertices, lie inside occupancy, and in independent mode have neither horizontal nor previous-row adjacency. Each dominating set has exactly one admissible row sequence with no terminal pending bits. At every state retain minimum cost and add multiplicities on ties. Normalize by subtracting 2w each coarse step. The row cycle is full, middle (columns 1 mod3 absent), full; next cycle starts full. Same normalized cost-and-multiplicity mapping at consecutive heights implies all future mappings identical, because the transfer is deterministic on mappings. Full vector equality certificates:
| w | Mode | Equal heights | States | Terminal count |
|---|---|---|---:|---:|
|1| independent |4,5|10|18|
|1| ordinary |4,5|13|98|
|2| independent |5,6|55|128|
|2| ordinary |7,8|139|992|

The full vectors are recorded in evidence/narrow-strips-v1/output.log and reproduced by independent shortest-cost and tight-edge counting. The formal row semantics and exact score recurrence are shared with [Width-three optimum counts](width-three-counts.md). Kernel numerical certificates and the original-graph bridge establish the stabilized width-one and width-two counts in both modes. Incorrect-count controls are rejected. The small-height exceptional values above are exact finite computations; they are not all separate kernel theorem targets.

## Width four: stabilization splits by domination type (2026-11-30)

**Theorem G4 (exact computer-assisted independent count, constructive ordinary growth).** On the same full coarse rectangle of width 4, the independent optimal count is 4608 for every h>=7. The ordinary optimal count is at least 2^floor((h-8)/3) for every h>=8. Thus universal ordinary fixed-width stabilization is false. The prior elongated rectangle theorem gives both minimum sizes 8h+2 for h>=6.

Independent proof: two separate integer evaluators in [the independent strip certificate](../tools/StripWideCertificate.py) compare every intermediate cost-and-count mapping for h1..9, including 1900 final states and complete equality at h8/h9. The terminal score at h7 is (2,4608); h8/h9 have the same score. Induction by the fixed deterministic normalized transfer gives the assertion for all subsequent heights. All multiplicities are arbitrary-precision integers. A one-count mutation fails vector equality.

Ordinary proof (no extrapolation). Encode a fine row by the 12-bit chosen mask with bit x indicating column x. A boundary state is (previous chosen mask,pending domination mask). Start with (0,0); the row masks repeat full/middle/full. The following row words have the indicated exact transitions and total chosen cardinalities:
| Word | Masks in successive rows | Transition | Cost |
|---|---|---|---:|
| P | 585,2048,292,1097,256,2084,649,0,2404,777,32,2180,529,64,2316,801,0,2124 | (0,0) -> s | 49 |
| A | 801,0,2124 | s -> s | 8 |
| B | 777,32,2180,529,64,2316,801,0,2124 | s -> s | 24 |
| Q | 777,32,2180,529,68,2321 | s -> (2321,0) | 17 |
Here s=(2124,769). For each local transition require chosen subset of the occupied row, preceding pending subset of chosen, and set next pending to occupied minus the union of previous chosen and current chosen with its two horizontal neighbors. Next pending must lie in the next row. The set-based checker verifies every entry of these four words. All lengths are multiples of three, so local transitions concatenate with the same row phase. The final pending mask is zero, so the concatenated word defines a dominating set in the actual finite graph.

Write h=8+3k+r with 0<=r<3. Independently choose k words, each either AAA or B, then concatenate P, the k chosen words, A repeated r times, Q. The length is exactly 3h; the total cost is 49+24k+8r+17=8h+2. Hence all resulting sets attain the prior minimum theorem. The choices have equal length and different first row masks (801 versus 777), so the map from binary words of length k to vertex subsets is injective. This proves the claimed bound for every h>=8. In fact all compositions of h-8 into 1 and 3 yield distinct covers via A/B: the first masks distinguish the first codeword, so induction gives the stronger lower bound f(h-8), f(0)=1, f(1)=f(2)=1, f(n)=f(n-1)+f(n-3) for n>=3. No assertion that these lower bounds count *all* optima.

The direct graph checker tested 765 distinct pumped covers at heights 8–31 and rejected a corrupted loop. Both integer evaluators agree on the independent normalized state tables. StripPump.lean proves the ordinary exponential lower bound; the 27 indexed transitions and final independent count theorem prove the 4608 stabilization. See [technical proof record](../verification/STRIP-GRAPH-RECEIPT.md) and [source manifest](../verification/StripIndexed4I.sha256).

## Prior-art boundary
The methods of fixed-width transfer matrices predate this research; no novelty claim for them. Miroslava Mihajlov Carević, "Domination number on an octagonal chain and an octagonal grid", DOI 10.3842/umzh.v76i12.7995, publisher abstract https://umj.imath.kiev.ua/index.php/umj/article/view/7995 (checked 2026-11-29/30): a chain of octagons sharing two vertices, unlike our disjoint rings. The 2024 Axioms paper "Total and Double Total Domination on Octagonal Grid", DOI 10.3390/axioms13110792, https://www.mdpi.com/2075-1680/13/11/792, studies different objectives and shared-vertex octagonal geometry. The truncated-square broadcast paper DOI10.1007/s40687-026-00623-0 also uses a different graph. These comparisons do not establish priority. The width-four example disproves universal stabilization of ordinary optimum counts for this graph family. The literature comparison is bounded; it does not establish priority.

## Verification

The narrow-strip and width-four growth packet passed Lean, NanoDa, the exported default kernel and Comparator. The separate width-four independent count packet (4608 for every h>=7) also passed all four, including all 27 local transitions and the final original-graph theorem. Wrong-target and admitted-proof controls rejected. Small exceptional counts are exact computational results unless separately kernel-certified; the stronger composition recurrence is an analytic lower bound, not a claim of exact ordinary multiplicities. See [verification](VERIFICATION.md).
