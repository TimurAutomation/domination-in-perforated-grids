import Geometry
import Mathlib.Data.Finset.Powerset

namespace M11GapCountSpec
open M11Geometry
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
end M11GapCountSpec
