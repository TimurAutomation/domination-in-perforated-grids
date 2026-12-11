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

namespace PerforatedGridProofFamilySpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)}
def shiftCell (d : Int) (p : Cell) : Cell := (p.1+d,p.2)
def shiftSet (d : Int) (V : Finset Cell) : Finset Cell := V.image (shiftCell d)
def copies : Nat → Finset Cell
  | 0 => ∅
  | n+1 => copies n ∪ shiftSet (5*(n:Int)) H
def graph (V : Finset Cell) : Finset Cell := (V ×ˢ offsets).image refineCell
def feasible (V D : Finset Cell) (ind : Bool) : Prop :=
  D⊆V ∧ (∀ p∈V, ∃ q∈D,p=q ∨ adjacent p q) ∧ (ind=true → independent D)
def minimum (V : Finset Cell) (ind : Bool) (k : Nat) : Prop :=
  (∃ D : Finset Cell,feasible V D ind ∧ D.card=k) ∧
  (∀ D : Finset Cell,feasible V D ind → k≤D.card)
theorem main (n : Nat) :
    minimum (graph (copies n)) false (19*n) ∧
    minimum (graph (copies n)) true (20*n) := by
  sorry -- statement-only challenge
end PerforatedGridProofFamilySpec

end
