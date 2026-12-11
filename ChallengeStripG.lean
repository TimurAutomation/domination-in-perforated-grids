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

namespace PerforatedGridProofStripSpec
open PerforatedGridProofGeometry

def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
def full (H : Finset Cell) (w h : Nat) : Prop :=
  ∀ x y : Int, (x,y)∈H ↔ 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)
open Classical in
noncomputable def minima (H : Finset Cell) (ind : Bool) (k : Nat) : Finset (Finset Cell) :=
  (graph H).powerset.filter (fun D => dominates H D ∧ (ind=true → independent D) ∧ D.card=k)

def exactCount (H : Finset Cell) (ind : Bool) (k n : Nat) : Prop :=
  (∃ D : Finset Cell,D⊆graph H ∧ dominates H D ∧ (ind=true → independent D) ∧ D.card=k) ∧
  (∀ D : Finset Cell,D⊆graph H → dominates H D → (ind=true → independent D) → k≤D.card) ∧
  (minima H ind k).card=n

theorem main :
    (∀ (H : Finset Cell) (h : Nat), full H 1 h → 4≤h → exactCount H false (2*h+2) 98) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 1 h → 4≤h → exactCount H true (2*h+2) 18) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 2 h → 7≤h → exactCount H false (4*h+2) 992) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 2 h → 5≤h → exactCount H true (4*h+2) 128) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 4 h → 8≤h →
      2^((h-8)/3) ≤ (minima H false (8*h+2)).card) := by
  sorry -- challenge statement only
end PerforatedGridProofStripSpec

end
