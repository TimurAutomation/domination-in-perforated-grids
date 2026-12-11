module

public import DecisionElim

@[expose] public section

namespace PerforatedGridProofDecisionElim

/-- A small local proof of a binary decision diagram operation.
No structural tree equality or recursive recomputation is needed at a merge. -/
def Rel (b : Bool) (s t u : Tree) : Prop :=
  ∀ a : Nat → Bool, eval a u = op b (eval a s) (eval a t)

theorem relLeaf (b : Bool) (x y : Nat) :
    Rel b (.leaf x) (.leaf y) (.leaf (op b x y)) := by intro a; rfl

theorem relComm (b : Bool) (s t u : Tree) (h : Rel b s t u) :
    Rel b t s u := by
  intro a
  rw [h a]
  cases b <;> simp [op,Nat.add_comm,min_comm]

theorem relLeft (b : Bool) (v : Nat) (l r t p q : Tree)
    (hl : Rel b l t p) (hr : Rel b r t q) :
    Rel b (.node v l r) t (.node v p q) := by
  intro a
  simp only [eval]
  split
  · exact hr a
  · exact hl a

theorem relLeftSame (b : Bool) (v : Nat) (l r t p : Tree)
    (hl : Rel b l t p) (hr : Rel b r t p) :
    Rel b (.node v l r) t p := by
  intro a
  simp only [eval]
  split
  · exact hr a
  · exact hl a

theorem relBoth (b : Bool) (v : Nat) (l r s t p q : Tree)
    (hl : Rel b l s p) (hr : Rel b r t q) :
    Rel b (.node v l r) (.node v s t) (.node v p q) := by
  intro a
  simp only [eval]
  split
  · exact hr a
  · exact hl a

theorem relBothSame (b : Bool) (v : Nat) (l r s t p : Tree)
    (hl : Rel b l s p) (hr : Rel b r t p) :
    Rel b (.node v l r) (.node v s t) p := by
  intro a
  simp only [eval]
  split
  · exact hr a
  · exact hl a

def Cert.plusRel {base : Nat → Tree} (s t : Cert base) (u : Tree)
    (h : Rel false s.tree t.tree u) : Cert base :=
  ⟨u,s.leaves++t.leaves,by
    intro a
    have hs:=s.sound a
    have ht:=t.sound a
    rw [h a,List.map_append,List.sum_append]
    simp only [op,Bool.false_eq_true,ite_false]
    omega⟩

def Cert.minRel {base : Nat → Tree} (v : Nat) (s : Cert base) (l r u : Tree)
    (ht:s.tree=.node v l r) (h : Rel true l r u) : Cert base :=
  ⟨u,s.leaves,by
    intro a
    have hs:=s.sound a
    rw [ht,eval] at hs
    rw [h a]
    simp only [op,ite_true]
    split at hs <;> omega⟩

#print axioms Cert.plusRel
#print axioms Cert.minRel
end PerforatedGridProofDecisionElim

end
