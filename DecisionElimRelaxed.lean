module

public import DecisionElimGraph

@[expose] public section

namespace PerforatedGridProofDecisionElim
open PerforatedGridProofGeometry PerforatedGridProofGeneral

/-- A boundary interface may receive arbitrary domination from outside.
The certificate only uses cover constraints away from that interface. -/
def dominatesExcept (H D R : Finset Cell) : Prop :=
  ∀ p∈block H, p∉R → ∃ q∈D, hit p q

def validRelaxed (vs : List Cell) (ind : Bool) (R : Finset Cell) (c : Constraint) : Prop :=
  validConstraint vs ind c ∧
  match c with
  | .cover i _ => vertexAt vs i∉R
  | .avoid _ _ => True

instance (vs : List Cell) (ind : Bool) (R : Finset Cell) (c : Constraint) :
    Decidable (validRelaxed vs ind R c) := by
  cases c <;> simp only [validRelaxed] <;> infer_instance

theorem relaxed_zero (vs : List Cell) (H D R : Finset Cell) (ind : Bool)
    (eq:vs.toFinset=block H) (hs:D⊆block H) (hd:dominatesExcept H D R)
    (hi:ind=true → independent D) (c : Constraint)
    (h:validRelaxed vs ind R c) : eval (selection vs D) (constraintTree c)=0 := by
  cases c with
  | cover i js =>
    obtain ⟨⟨hb,hnear⟩,hr⟩:=h
    have hm:vertexAt vs i∈block H := by
      rw [←eq,List.mem_toFinset]
      exact at_mem vs i hb
    obtain ⟨q,hq,hitq⟩:=hd _ hm hr
    have hqv:q∈vs := by rw [←List.mem_toFinset,eq]; exact hs hq
    obtain ⟨j,hj,_,he⟩:=hnear q (hit_near _ _ hitq) hqv
    apply coverTree_zero
    exact ⟨j,hj,by simp [selection,he,hq]⟩
  | avoid i j =>
    obtain ⟨hind,hij⟩:=h.1
    have hd' := hi hind
    simp only [constraintTree,avoidTree,eval,selection]
    by_cases hp:vertexAt vs i∈D
    · by_cases hq:vertexAt vs j∈D
      · exact False.elim (hd' _ hp _ hq hij)
      · simp [hp,hq]
    · simp [hp]

theorem relaxed_sum (vs : List Cell) (H D R : Finset Cell) (ind : Bool)
    (eq:vs.toFinset=block H) (hs:D⊆block H) (hd:dominatesExcept H D R)
    (hi:ind=true → independent D) (cs : List Constraint)
    (valid:∀ c∈cs,validRelaxed vs ind R c) :
    (cs.map (fun c=>eval (selection vs D) (constraintTree c))).sum=0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [relaxed_zero vs H D R ind eq hs hd hi c (valid c (by simp))]
    rw [ih (fun c h=>valid c (by simp [h]))]

theorem relaxed_budget (vs : List Cell) (H D R : Finset Cell) (ind : Bool)
    (nd:vs.Nodup) (eq:vs.toFinset=block H) (hs:D⊆block H)
    (hd:dominatesExcept H D R) (hi:ind=true → independent D)
    (cs : List Constraint) (valid:∀ c∈cs,validRelaxed vs ind R c) :
    ((List.range (baseList vs cs).length).map (fun i=>eval (selection vs D) (base vs cs i))).sum=D.card := by
  change ((List.range (baseList vs cs).length).map ((fun t=>eval (selection vs D) t) ∘ base vs cs)).sum=D.card
  rw [←List.map_map,base_map,baseList,List.map_append,List.sum_append,List.map_map,List.map_map]
  simp only [Function.comp_def]
  rw [cost_sum vs D nd (by rw [eq]; exact hs)]
  rw [relaxed_sum vs H D R ind eq hs hd hi cs valid,Nat.add_zero]

theorem relaxed_lower (vs : List Cell) (H R : Finset Cell) (ind : Bool)
    (nd:vs.Nodup) (eq:vs.toFinset=block H) (cs : List Constraint)
    (valid:∀ c∈cs,validRelaxed vs ind R c)
    (cert : Cert (base vs cs)) (k : Nat) (ht:cert.tree=.leaf k)
    (hp:cert.leaves.Perm (List.range (baseList vs cs).length)) :
    ∀ D : Finset Cell,D⊆block H → dominatesExcept H D R →
      (ind=true → independent D) → k≤D.card := by
  intro D hs hd hi
  have b:=cert.result k ht _ hp (selection vs D)
  rw [relaxed_budget vs H D R ind nd eq hs hd hi cs valid] at b
  exact b

#print axioms relaxed_lower
end PerforatedGridProofDecisionElim

end
