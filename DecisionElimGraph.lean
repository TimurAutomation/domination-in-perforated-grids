module

public import DecisionElim

@[expose] public section

namespace PerforatedGridProofDecisionElim
open PerforatedGridProofGeometry PerforatedGridProofGeneral

/-- Vertex numbering is arbitrary. It is an explicit list of the original
    fine-grid vertices, not a surrogate graph. -/
def vertexAt (vs : List Cell) (i : Nat) : Cell := vs[i]?.getD (0,0)
def selection (vs : List Cell) (D : Finset Cell) (i : Nat) : Bool :=
  decide (vertexAt vs i∈D)

def cost (i : Nat) : Tree := .node i (.leaf 0) (.leaf 1)
def coverTree : List Nat → Tree
  | [] => .leaf 281
  | i::is => mk i (coverTree is) (.leaf 0)

def avoidTree (i j : Nat) : Tree := .node i (.leaf 0) (.node j (.leaf 0) (.leaf 281))

inductive Constraint where
  | cover : Nat → List Nat → Constraint
  | avoid : Nat → Nat → Constraint
deriving DecidableEq, Repr

def constraintTree : Constraint → Tree
  | .cover _ js => coverTree js
  | .avoid i j => avoidTree i j

def near (p : Cell) : List Cell :=
  [p,(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)]

theorem hit_near (p q : Cell) (h : hit p q) : q∈near p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [hit,adjacent,Prod.mk.injEq] at h
  simp only [near,List.mem_cons,List.mem_singleton,Prod.mk.injEq]
  omega

/-- The domination clause includes every original closed neighbor. It may
    contain additional indices, which only relaxes a lower-bound encoding.
    Avoid clauses are allowed only for actual edges in independent mode. -/
def validConstraint (vs : List Cell) (ind : Bool) : Constraint → Prop
  | .cover i js => i<vs.length ∧
      ∀ q∈near (vertexAt vs i), q∈vs → ∃ j∈js,j<vs.length ∧ vertexAt vs j=q
  | .avoid i j => ind=true ∧ adjacent (vertexAt vs i) (vertexAt vs j)

instance (vs : List Cell) (ind : Bool) (c : Constraint) :
    Decidable (validConstraint vs ind c) := by
  cases c with
  | cover i js => simp only [validConstraint]; infer_instance
  | avoid i j => simp only [validConstraint,adjacent]; infer_instance

theorem coverTree_zero (a : Nat → Bool) (js : List Nat)
    (h : ∃ j∈js,a j=true) : eval a (coverTree js)=0 := by
  induction js with
  | nil => simp at h
  | cons i is ih =>
    simp only [coverTree,eval_mk,eval]
    by_cases hi:a i=true
    · simp [hi]
    · have h' : ∃ j∈is,a j=true := by
        obtain ⟨j,hj,hv⟩:=h
        rcases List.mem_cons.mp hj with rfl|hj
        · exact False.elim (hi hv)
        · exact ⟨j,hj,hv⟩
      simp [hi,ih h']

theorem at_mem (vs : List Cell) (i : Nat) (h:i<vs.length) : vertexAt vs i∈vs := by
  simp only [vertexAt,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem _

theorem constraint_zero (vs : List Cell) (H D : Finset Cell) (ind : Bool)
    (eq:vs.toFinset=block H) (hs:D⊆block H) (hd:dominatesMask H D)
    (hi:ind=true → independent D) (c : Constraint)
    (h:validConstraint vs ind c) : eval (selection vs D) (constraintTree c)=0 := by
  cases c with
  | cover i js =>
    obtain ⟨hb,hnear⟩:=h
    have hm:vertexAt vs i∈block H := by
      rw [←eq,List.mem_toFinset]
      exact at_mem vs i hb
    obtain ⟨q,hq,hitq⟩:=hd _ hm
    have hqv:q∈vs := by rw [←List.mem_toFinset,eq]; exact hs hq
    obtain ⟨j,hj,_,he⟩:=hnear q (hit_near _ _ hitq) hqv
    apply coverTree_zero
    exact ⟨j,hj,by simp [selection,he,hq]⟩
  | avoid i j =>
    obtain ⟨hind,hij⟩:=h
    have hd' := hi hind
    simp only [constraintTree,avoidTree,eval,selection]
    by_cases hp:vertexAt vs i∈D
    · by_cases hq:vertexAt vs j∈D
      · exact False.elim (hd' _ hp _ hq hij)
      · simp [hp,hq]
    · simp [hp]

theorem map_at (xs : List Cell) : (List.range xs.length).map (vertexAt xs)=xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [vertexAt,List.getElem?_eq_getElem h2]

theorem bool_sum (xs : List Cell) (D : Finset Cell) :
    (xs.map (fun p=>if p∈D then 1 else 0)).sum=(xs.filter (fun p=>decide (p∈D))).length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp:p∈D <;> simp [hp,ih,Nat.add_comm]

theorem cost_sum (vs : List Cell) (D : Finset Cell)
    (nd:vs.Nodup) (hs:D⊆vs.toFinset) :
    ((List.range vs.length).map (fun i=>eval (selection vs D) (cost i))).sum=D.card := by
  let f := vs.filter (fun p=>decide (p∈D))
  have hmap : (List.range vs.length).map (fun i=>eval (selection vs D) (cost i)) =
      vs.map (fun p=>if p∈D then 1 else 0) := by
    calc
      _ = ((List.range vs.length).map (vertexAt vs)).map (fun p=>if p∈D then 1 else 0) := by
        simp [List.map_map,Function.comp_def,cost,eval,selection]
      _ = _ := by rw [map_at]
  rw [hmap,bool_sum]
  have e:f.toFinset=D := by
    ext p
    simp only [f,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun hp=>⟨List.mem_toFinset.mp (hs hp),hp⟩⟩
  change f.length=D.card
  rw [←e,List.toFinset_card_of_nodup (nd.filter _)]

def baseList (vs : List Cell) (cs : List Constraint) : List Tree :=
  (List.range vs.length).map cost ++ cs.map constraintTree

def base (vs : List Cell) (cs : List Constraint) (i : Nat) : Tree :=
  (baseList vs cs)[i]?.getD (.leaf 0)

theorem base_map (vs : List Cell) (cs : List Constraint) :
    (List.range (baseList vs cs).length).map (base vs cs)=baseList vs cs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [base,List.getElem?_eq_getElem h2]

theorem constraint_sum (vs : List Cell) (H D : Finset Cell) (ind : Bool)
    (eq:vs.toFinset=block H) (hs:D⊆block H) (hd:dominatesMask H D)
    (hi:ind=true → independent D) (cs : List Constraint)
    (valid:∀ c∈cs,validConstraint vs ind c) :
    (cs.map (fun c=>eval (selection vs D) (constraintTree c))).sum=0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [constraint_zero vs H D ind eq hs hd hi c (valid c (by simp))]
    rw [ih (fun c h=>valid c (by simp [h]))]

theorem graph_budget (vs : List Cell) (H D : Finset Cell) (ind : Bool)
    (nd:vs.Nodup) (eq:vs.toFinset=block H) (hs:D⊆block H)
    (hd:dominatesMask H D) (hi:ind=true → independent D)
    (cs : List Constraint) (valid:∀ c∈cs,validConstraint vs ind c) :
    ((List.range (baseList vs cs).length).map (fun i=>eval (selection vs D) (base vs cs i))).sum=D.card := by
  change ((List.range (baseList vs cs).length).map ((fun t=>eval (selection vs D) t) ∘ base vs cs)).sum=D.card
  rw [←List.map_map,base_map,baseList,List.map_append,List.sum_append,List.map_map,List.map_map]
  simp only [Function.comp_def]
  rw [cost_sum vs D nd (by rw [eq]; exact hs)]
  rw [constraint_sum vs H D ind eq hs hd hi cs valid,Nat.add_zero]

theorem graph_lower (vs : List Cell) (H : Finset Cell) (ind : Bool)
    (nd:vs.Nodup) (eq:vs.toFinset=block H) (cs : List Constraint)
    (valid:∀ c∈cs,validConstraint vs ind c)
    (cert : Cert (base vs cs)) (k : Nat) (ht:cert.tree=.leaf k)
    (hp:cert.leaves.Perm (List.range (baseList vs cs).length)) :
    ∀ D : Finset Cell,D⊆block H → dominatesMask H D →
      (ind=true → independent D) → k≤D.card := by
  intro D hs hd hi
  have b:=cert.result k ht _ hp (selection vs D)
  rw [graph_budget vs H D ind nd eq hs hd hi cs valid] at b
  exact b

#print axioms graph_lower
end PerforatedGridProofDecisionElim

end
