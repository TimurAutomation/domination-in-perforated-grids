import Geometry

namespace M11GapSpec
open M11Geometry
def H : Finset Cell := {(0,0),(1,0),(1,1),(2,1),(0,2),(1,2),(2,2),(1,3)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card≤19) ∧
    (∀ E : Finset Cell,E⊆graph → dominates E → independent E → 20≤E.card) := by
  sorry -- statement-only challenge
end M11GapSpec
