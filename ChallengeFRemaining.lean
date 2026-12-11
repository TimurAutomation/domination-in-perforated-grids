module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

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

namespace PerforatedGridProofGapCountSpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
open Classical in
noncomputable def minima (ind : Bool) (k : Int) : Finset (Finset Cell) :=
  graph.powerset.filter (fun D=>dominates D ∧ (ind=true → independent D) ∧ (D.card:Int)=k)
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card=19) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → 19≤D.card) ∧
    (minima false 19).card=147 ∧
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ independent D ∧ D.card=20) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → independent D → 20≤D.card) ∧
    (minima true 20).card=3834 := by
  sorry -- statement-only challenge
end PerforatedGridProofGapCountSpec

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
