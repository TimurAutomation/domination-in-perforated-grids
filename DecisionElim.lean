module

public import Generalization

@[expose] public section

namespace PerforatedGridProofDecisionElim
open PerforatedGridProofGeometry PerforatedGridProofGeneral

/-- Finite algebraic decision diagrams, with nonnegative cost leaves. -/
inductive Tree where
  | leaf : Nat → Tree
  | node : Nat → Tree → Tree → Tree
deriving DecidableEq, Repr

def eval (a : Nat → Bool) : Tree → Nat
  | .leaf n => n
  | .node v l r => if a v then eval a r else eval a l

def mk (v : Nat) (l r : Tree) : Tree :=
  if l=r then l else .node v l r

theorem eval_mk (a : Nat → Bool) (v : Nat) (l r : Tree) :
    eval a (mk v l r)=if a v then eval a r else eval a l := by
  unfold mk
  split
  · next h => subst r; split <;> rfl
  · rfl

/-- Saturation at 281 never increases a cost. Fuel exhaustion also yields
    a lower bound (zero), so the checker does not assume termination of
    any untrusted symbolic construction. -/
def op (isMin : Bool) (x y : Nat) : Nat :=
  if isMin then min x y else min 281 (x+y)

theorem op_mono (b : Bool) {x y u v : Nat} (hx:x≤u) (hy:y≤v) :
    op b x y≤op b u v := by
  cases b <;> simp [op] <;> omega

def combine (b : Bool) : Nat → Tree → Tree → Tree
  | 0, _, _ => .leaf 0
  | n+1, .leaf x, .leaf y => .leaf (op b x y)
  | n+1, .node v l r, .leaf y =>
      mk v (combine b n l (.leaf y)) (combine b n r (.leaf y))
  | n+1, .leaf x, .node v l r =>
      mk v (combine b n (.leaf x) l) (combine b n (.leaf x) r)
  | n+1, .node v l r, .node w p q =>
      if v=w then mk v (combine b n l p) (combine b n r q)
      else if v<w then mk v (combine b n l (.node w p q)) (combine b n r (.node w p q))
      else mk w (combine b n (.node v l r) p) (combine b n (.node v l r) q)

theorem combine_le (b : Bool) (n : Nat) (s t : Tree) (a : Nat → Bool) :
    eval a (combine b n s t)≤op b (eval a s) (eval a t) := by
  induction n generalizing s t with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases s with
    | leaf x =>
      cases t with
      | leaf y => exact Nat.le_refl _
      | node v l r =>
        simp only [combine,eval_mk,eval]
        split <;> rename_i h
        · exact ih _ _
        · exact ih _ _
    | node v l r =>
      cases t with
      | leaf y =>
        simp only [combine,eval_mk,eval]
        split <;> rename_i h
        · exact ih _ _
        · exact ih _ _
      | node w p q =>
        simp only [combine]
        split
        · next h =>
          subst w
          simp only [eval_mk,eval]
          split <;> exact ih _ _
        · split
          · simp only [eval_mk,eval]
            by_cases h:a v
            · simp only [h,if_true]; exact ih _ _
            · simp only [h,if_false]; exact ih _ _
          · simp only [eval_mk,eval]
            by_cases h:a w
            · simp only [h,if_true]; exact ih _ _
            · simp only [h,if_false]; exact ih _ _

def eliminate (v : Nat) (t : Tree) : Tree :=
  match t with
  | .leaf _ => t
  | .node w l r => if v=w then combine true 32 l r else t

theorem eliminate_le (v : Nat) (t : Tree) (a : Nat → Bool) :
    eval a (eliminate v t)≤eval a t := by
  cases t with
  | leaf n => exact Nat.le_refl _
  | node w l r =>
    simp only [eliminate]
    by_cases hw:v=w
    · rw [if_pos hw]
      have h:=combine_le true 32 l r a
      simp only [op,ite_true] at h
      simp only [eval]
      split <;> omega
    · rw [if_neg hw]

theorem plus_le (s t : Tree) (a : Nat → Bool) :
    eval a (combine false 32 s t)≤eval a s+eval a t := by
  have h:=combine_le false 32 s t a
  simp [op] at h
  omega

/-- Every input factor used by a certificate is recorded. Replacing a
    collection of factors by its combined/minimized decision diagram gives
    a universal pointwise lower bound. The final leaf accounting must match
    the original factors, ruling out accidental duplicate cost charges. -/
structure Cert (base : Nat → Tree) where
  tree : Tree
  leaves : List Nat
  sound : ∀ a : Nat→Bool, eval a tree≤(leaves.map (fun i=>eval a (base i))).sum

def Cert.zero (base : Nat → Tree) : Cert base :=
  ⟨.leaf 0,[],by intro a; exact Nat.le_refl _⟩

def Cert.input (base : Nat → Tree) (i : Nat) : Cert base :=
  ⟨base i,[i],by intro a; simp [List.sum_cons]⟩

def Cert.plus {base : Nat→Tree} (s t : Cert base) (u : Tree)
    (h:u=combine false 32 s.tree t.tree) : Cert base :=
  ⟨u,s.leaves++t.leaves,by
    intro a
    have hs:=s.sound a
    have ht:=t.sound a
    rw [h,List.map_append,List.sum_append]
    exact (plus_le s.tree t.tree a).trans (Nat.add_le_add hs ht)⟩

def Cert.minimize {base : Nat→Tree} (v : Nat) (s : Cert base) (u : Tree)
    (h:u=eliminate v s.tree) : Cert base :=
  ⟨u,s.leaves,by intro a; rw [h]; exact (eliminate_le v s.tree a).trans (s.sound a)⟩

theorem Cert.result {base : Nat→Tree} (c : Cert base) (k : Nat)
    (ht:c.tree=.leaf k) (ids : List Nat) (hp:c.leaves.Perm ids) (a : Nat→Bool) :
    k≤(ids.map (fun i=>eval a (base i))).sum := by
  have h:=c.sound a
  rw [ht,eval] at h
  rw [(hp.map (fun i=>eval a (base i))).sum_eq] at h
  exact h

def foldTrees (ts : List Tree) : Tree :=
  ts.foldl (combine false 32) (.leaf 0)

theorem fold_le_aux (a : Nat→Bool) (ts : List Tree) (s : Tree) :
    eval a (ts.foldl (combine false 32) s)≤eval a s+(ts.map (eval a)).sum := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    have h:=ih (combine false 32 s t)
    have h' := plus_le s t a
    omega

theorem fold_le (a : Nat→Bool) (ts : List Tree) :
    eval a (foldTrees ts)≤(ts.map (eval a)).sum := by
  simpa [foldTrees,eval] using fold_le_aux a ts (.leaf 0)

theorem cert_sum {base : Nat→Tree} (cs : List (Cert base)) (a : Nat→Bool) :
    (cs.map (fun c=>eval a c.tree)).sum ≤
      ((cs.flatMap Cert.leaves).map (fun i=>eval a (base i))).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    exact Nat.add_le_add (c.sound a) ih

def Cert.group {base : Nat→Tree} (v : Nat) (cs : List (Cert base)) (t : Tree)
    (h:t=eliminate v (foldTrees (cs.map Cert.tree))) : Cert base :=
  ⟨t,cs.flatMap Cert.leaves,by
    intro a
    rw [h]
    have h1:=eliminate_le v (foldTrees (cs.map Cert.tree)) a
    have h2:=fold_le a (cs.map Cert.tree)
    rw [List.map_map] at h2
    exact h1.trans (h2.trans (cert_sum cs a))⟩

#print axioms Cert.group
#print axioms Cert.result
end PerforatedGridProofDecisionElim

end
