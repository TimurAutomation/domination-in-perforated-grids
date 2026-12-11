module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Statement of record. Definitions describe the graph or exact counting model. Deliberate theorem placeholders are only for Comparator; the Solution is compiled separately. -/

@[expose] public section

namespace PerforatedGridProofGeometry

/-- Integer lattice coordinates. -/
abbrev Cell := Int × Int

/-- The eight cells of a 3 by 3 block with its centre removed. -/
def offsets : Finset Cell :=
  {(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)}

/-- Embed one offset in its coarse block. -/
def refineCell (p : Cell × Cell) : Cell :=
  (3*p.1.1+p.2.1,3*p.1.2+p.2.2)

/-- Ordinary nearest-neighbour adjacency, equivalently Manhattan distance one. -/
def adjacent (p q : Cell) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

/-- A set of vertices containing no adjacent pair. -/
def independent (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adjacent p q

/-- Membership in the closed neighbourhood of the second vertex. -/
def hit (p q : Cell) : Prop := p=q ∨ adjacent p q

end PerforatedGridProofGeometry

namespace PerforatedGridProofFrameSpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,2),(1,7),(2,0),(2,2),(2,4),(2,7),(3,0),(3,2),(3,3),(3,4),(3,5),(3,7),(4,0),(4,3),(4,4),(4,7),(5,0),(5,7),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card=74) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → 74≤D.card) ∧
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ independent D ∧ D.card=75) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → independent D → 75≤D.card) := by
  sorry -- statement-only challenge
end PerforatedGridProofFrameSpec

end
