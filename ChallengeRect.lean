module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Statement of record. Definitions describe the graph or exact counting model. Deliberate theorem placeholders are only for Comparator; the Solution is compiled separately. -/

@[expose] public section

namespace M11Geometry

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

end M11Geometry

namespace M11RectSpec
open M11Geometry
/-- Vertices of the perforated graph obtained by expanding the coarse mask. -/
def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
/-- Every graph vertex meets the closed neighbourhood of a chosen vertex. -/
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
/-- Exact ordinary and independent domination minima in a full coarse rectangle. -/
theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (full : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) → (x,y)∈H) :
    let k := 2*H.card+(if w≤h+1 ∧ h≤w+1 then 1 else 2)
    (∀ D : Finset Cell, D⊆graph H → dominates H D → k≤D.card) ∧
    ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=k := by
  sorry -- statement oracle only
end M11RectSpec

end
