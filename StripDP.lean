module

public import StripRows

@[expose] public section

namespace PerforatedGridProofStripDP
open PerforatedGridProofStrip PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStripRows

/-- An independent semantic description of the minimum and its multiplicity.
    Equal weights still count as distinct paths in the input list. -/
theorem score_spec (xs : List Int) :
    match score xs with
    | none => xs=[]
    | some (c,n) => c∈xs ∧ (∀ x∈xs,c≤x) ∧ n=(xs.filter (fun x=>x==c)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : score xs with
    | none =>
      rw [e] at ih
      subst xs
      simp [score,merge]
    | some pair =>
      rcases pair with ⟨c,n⟩
      rw [e] at ih
      obtain ⟨mem,low,cnt⟩:=ih
      simp only [score,e,merge]
      by_cases xc : x<c
      · rw [if_pos xc]
        have empty : xs.filter (fun y=>y==x)=[] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have h:=low y hy
          simp
          omega
        simp [empty]
        intro y hy
        have h:=low y hy
        omega
      · rw [if_neg xc]
        by_cases cx : c<x
        · rw [if_pos cx]
          have ne : x≠c := by omega
          simp [mem,cnt,ne,show c≤x by omega]
          exact low
        · rw [if_neg cx]
          have eq : x=c := by omega
          subst x
          simp [mem,cnt,Nat.add_comm]
          exact low

def mergeAll : List Score → Score
  | [] => none
  | a::as => merge a (mergeAll as)

theorem mergeAll_score_flatMap {α : Type} (xs : List α) (f : α→List Int) :
    score (xs.flatMap f)=mergeAll (xs.map (fun a=>score (f a))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,score_append,ih,List.map_cons,mergeAll]

/-- Incoming edge list for each target; parallel edges represent different
    choices. This is a semantic specification, independent of HashMap. -/
abbrev Incoming (σ : Type) := σ → List (σ × Int)

def pathStep {σ : Type} (E : Incoming σ) (P : σ→List Int) (q : σ) : List Int :=
  (E q).flatMap (fun e=>(P e.1).map (fun x=>x+e.2))

def scoreStep {σ : Type} (E : Incoming σ) (S : σ→Score) (q : σ) : Score :=
  mergeAll ((E q).map (fun e=>shift e.2 (S e.1)))

theorem step_exact {σ : Type} (E : Incoming σ) (P : σ→List Int) (q : σ) :
    score (pathStep E P q)=scoreStep E (fun p=>score (P p)) q := by
  unfold pathStep scoreStep
  rw [mergeAll_score_flatMap]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact score_shift (P a.1) a.2

def paths {σ : Type} (E : Incoming σ) (P : σ→List Int) : Nat→σ→List Int
  | 0 => P
  | n+1 => pathStep E (paths E P n)

def dp {σ : Type} (E : Incoming σ) (S : σ→Score) : Nat→σ→Score
  | 0 => S
  | n+1 => scoreStep E (dp E S n)

theorem dp_exact {σ : Type} (E : Incoming σ) (P : σ→List Int) (n : Nat) (q : σ) :
    dp E (fun p=>score (P p)) n q=score (paths E P n q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [dp,paths,step_exact]
    congr 1
    funext p
    exact ih p

theorem all_future_scores {σ : Type} (E : Incoming σ) (S : σ→Score) (b : Nat)
    (fix : ∀ q,dp E S (b+1) q=dp E S b q) :
    ∀ n≥b, ∀ q, dp E S n q=dp E S b q := by
  have eq : dp E S (b+1)=dp E S b := funext fix
  have step : ∀ n,dp E S (n+1)=scoreStep E (dp E S n) := fun _=>rfl
  intro n hn q
  exact congrFun (terminal_stabilization (scoreStep E) (dp E S) id b step eq n hn) q

/-- Count of paths accepted by a fixed terminal state set, not just a
    count of states. -/
def accepted {σ : Type} (Q : List σ) (P : σ→List Int) : List Int :=
  Q.flatMap P

def acceptedScore {σ : Type} (Q : List σ) (S : σ→Score) : Score :=
  mergeAll (Q.map S)

theorem accepted_exact {σ : Type} (Q : List σ) (E : Incoming σ) (P : σ→List Int) (n : Nat) :
    acceptedScore Q (dp E (fun p=>score (P p)) n)=score (accepted Q (paths E P n)) := by
  rw [accepted,mergeAll_score_flatMap]
  unfold acceptedScore
  congr 1
  apply List.map_congr_left
  intro q hq
  exact dp_exact E P n q

theorem accepted_stabilization {σ : Type} (Q : List σ) (E : Incoming σ) (P : σ→List Int) (b : Nat)
    (fix : ∀ q,dp E (fun p=>score (P p)) (b+1) q=dp E (fun p=>score (P p)) b q) :
    ∀ n≥b, score (accepted Q (paths E P n))=score (accepted Q (paths E P b)) := by
  intro n hn
  rw [←accepted_exact,←accepted_exact]
  congr 1
  funext q
  exact all_future_scores E _ b fix n hn q

/-- Graph row decomposition, with no lower bound on width or height. -/
def rowOf (D : Finset Cell) (y : Int) : Finset Int :=
  (D.filter (fun p=>p.2=y)).image Prod.fst

theorem rowOf_mem (D : Finset Cell) (x y : Int) :
    x∈rowOf D y ↔ (x,y)∈D := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hp,he⟩:=Finset.mem_image.mp h
    obtain ⟨hd,hy⟩:=Finset.mem_filter.mp hp
    change v=y at hy
    change u=x at he
    subst u
    subst v
    exact hd
  · intro h
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem rowOf_injective : Function.Injective (fun D : Finset Cell=>rowOf D) := by
  intro D E h
  ext p
  rcases p with ⟨x,y⟩
  change rowOf D=rowOf E at h
  rw [←rowOf_mem D x y,←rowOf_mem E x y,h]

theorem full_row_shape_any (H : Finset Cell) (w h : Nat)
    (bounds : ∀ x y : Int, (x,y)∈H ↔ 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)) (x y : Int) :
    (x,y)∈block H ↔ 0≤x ∧ x<3*(w:Int) ∧ 0≤y ∧ y<3*(h:Int) ∧
      ¬(x%3=1 ∧ y%3=1) := by
  rw [block_mem,bounds]
  omega

theorem row_local_dom (V D : Finset Cell) :
    (∀ p∈V, ∃ q∈D,p=q ∨ adjacent p q) ↔
      ∀ x y : Int, x∈rowOf V y →
        x∉rowOf D y → x-1∉rowOf D y → x+1∉rowOf D y →
        x∉rowOf D (y-1) → x∈rowOf D (y+1) := by
  rw [domination_rows]
  simp only [rowOf_mem,pending]
  constructor
  · intro hd x y a b c d e
    exact hd x y ⟨a,b,c,d,e⟩
  · intro hd x y ⟨a,b,c,d,e⟩
    exact hd x y a b c d e

theorem row_local_ind (D : Finset Cell) :
    independent D ↔ ∀ x y : Int, x∈rowOf D y →
      x+1∉rowOf D y ∧ x∉rowOf D (y+1) := by
  rw [independence_rows]
  simp only [rowOf_mem]

#print axioms score_spec
#print axioms dp_exact
#print axioms accepted_stabilization
#print axioms rowOf_injective
#print axioms full_row_shape_any
#print axioms row_local_dom
#print axioms row_local_ind
end PerforatedGridProofStripDP

end
