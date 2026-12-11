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

namespace PerforatedGridProofKingSpec
open PerforatedGridProofGeometry

def touches (p q : Cell) : Prop :=
  (p.1≤q.1+1 ∧ q.1≤p.1+1) ∧ (p.2≤q.2+1 ∧ q.2≤p.2+1)
def dominates (G D : Finset Cell) : Prop := ∀ p∈G,∃ q∈D,touches p q
def separated (D : Finset Cell) : Prop := ∀ p∈D,∀ q∈D,p≠q → ¬touches p q
open Classical in
noncomputable def optima (G : Finset Cell) (h : Nat) : Finset (Finset Cell) :=
  G.powerset.filter (fun D=>dominates G D ∧ D.card=h+1)

theorem main (h : Nat) (hh:0<h) (G : Finset Cell)
    (shape:∀ x y : Int,(x,y)∈G ↔ 0≤x ∧ x<3 ∧ 0≤y ∧ y<3*(h:Int) ∧ ¬(x=1 ∧ y%3=1)) :
    (∃ D : Finset Cell,D⊆G ∧ dominates G D ∧ separated D ∧ D.card=h+1) ∧
    (∀ D : Finset Cell,D⊆G → dominates G D → h+1≤D.card) ∧
    (∀ D∈optima G h,separated D) ∧ (optima G h).card=max 2 h := by
  sorry -- independent challenge statement only
end PerforatedGridProofKingSpec

end
