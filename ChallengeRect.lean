import Geometry

namespace M11RectSpec
open M11Geometry
def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (full : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) → (x,y)∈H) :
    let k := 2*H.card+(if w≤h+1 ∧ h≤w+1 then 1 else 2)
    (∀ D : Finset Cell, D⊆graph H → dominates H D → k≤D.card) ∧
    ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=k := by
  sorry -- statement oracle only
end M11RectSpec
