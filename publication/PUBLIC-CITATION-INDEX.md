# Citation and discovery index

The three papers are separate mathematical articles within one reproducible source library. Cite the exact revision of the paper used; the historical identifiers below refer to earlier public copies.

## Papers and citations

- **Domination in perforated block grids: structural extensions of the Sierpinski carpet graph (OEIS A291775)** — [existing Hexagon record v2](https://hexagonmath.org/2612.00045v2), [previous version PDF](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/cabdbc328e46c900f06a00e36a57b3af6643fc3f/publication/structural-paper.pdf).
- **Counting minimum dominating sets in perforated grids derived from the Sierpinski carpet graph** — [existing Zenodo version DOI](https://doi.org/10.5281/zenodo.24774415), [previous version PDF](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/cabdbc328e46c900f06a00e36a57b3af6643fc3f/publication/enumeration-paper.pdf).
- **Domination and minimum dominating-set counts in a periodic perforated king graph** — [previous version PDF](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/cabdbc328e46c900f06a00e36a57b3af6643fc3f/publication/king-paper.pdf). A separate bibliographic record is pending.

Author: Timur Bakhodirkhodzhaev. MSC 2020: 05C69. The original carpet problem is [OEIS A291775](https://oeis.org/A291775); the articles study its extensions.

## Mathematical results by article and theorem

| Article / theorem | Question and proved answer |
|---|---|
| Structural 1 | For a finite mask of B blocks, 2B ≤ γ ≤ i ≤ 2B + min(s+t,s′+t′), with the source and sink counts defined in the paper. |
| Structural 2 | Complete frames have γ ≥ 2B+1; the opposite-pair blocked-corner condition strengthens this to 2B+2. The corresponding diagonal upper construction yields equality when the minimum source-plus-sink count is two. |
| Structural 3 | For full rectangles w,h ≥ 3, γ = i = 2wh+1 if the dimensions differ by at most one, and 2wh+2 otherwise. |
| Structural 4 | Complete frames with unique sources and sinks in both diagonal orientations have γ = i; the staircase criterion decides between 2B+1 and 2B+2. |
| Structural 5 | The exact row-transfer recurrence computes both minimum cardinalities and counts of optimum subsets for any finite mask in the specified box. |
| Structural 6 | A connected complete-frame family of coarse width 11 has i−γ ≥ ceil(n/2)−2 for n ≥ 1; the additive difference is unbounded. |
| Enumeration 1 | On squares m×m and adjacent-dimension rectangles m×(m+1), m ≥ 3, the numbers of minimum independent dominating sets are 8m−12 and 4m−4, respectively. |
| Enumeration 2 | At coarse width three, the ordinary count is 7098 for h ≥ 9 and the independent count is 1152 for h ≥ 6; both respective minima are 6h+2. |
| Enumeration 3 | The ordinary/independent counts at width one are 98/18 for h ≥ 4. At width two they are 992 for h ≥ 7 and 128 for h ≥ 5. At width four the independent count is 4608 for h ≥ 7. |
| Enumeration 4 | At width four the ordinary minimum-set count is at least 2^floor((h−8)/3) for h ≥ 8. This is a lower bound, not an exact multiplicity formula. |
| King | On the three-column king graph of height 3h with the center of each triple removed (h ≥ 1), γ = i = h+1; there are exactly max(2,h) minima, all independent. |


Read [formal statements](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/cabdbc328e46c900f06a00e36a57b3af6643fc3f/ChallengeAll.lean) and the [pinned proof snapshot](https://github.com/TimurAutomation/domination-in-perforated-grids/tree/cabdbc328e46c900f06a00e36a57b3af6643fc3f). Mathematical hypotheses and exact formulas are in the papers and formal statements. The [verification supplement](https://github.com/TimurAutomation/domination-in-perforated-grids/blob/cabdbc328e46c900f06a00e36a57b3af6643fc3f/publication/VERIFICATION-SUPPLEMENT.md) and published proof README identify the exact declarations, certificates and structural lemmas. The known original carpet result is a baseline rather than a new extension claim.

Cite the article's author, exact title, version/date, theorem number and assigned DOI or stable URL. For formal verification cite the pinned proof snapshot and declaration separately. The earlier article identifiers do not identify revised files.
