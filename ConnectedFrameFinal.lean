module

public import ConnectedFrameLower
public import ConnectedFrameUpper
public import ConnectedFramePaths

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral

theorem module_card (j : Nat) : (module j).card=35 := by
  rw [module,moved_card]
  decide

theorem modules_card (n : Nat) : (modules n).card=35*n := by
  classical
  unfold modules
  have hd : (↑(Finset.range n) : Set Nat).PairwiseDisjoint module := by
    intro j hj k hk he
    change Disjoint (module j) (module k)
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h1 h2
    have a:=module_bounds j x y h1
    have b:=module_bounds k x y h2
    unfold start at a b
    omega
  rw [Finset.card_biUnion hd]
  simp [module_card,Nat.mul_comm]

theorem family_card (n : Nat) : (family n).card=56*n+22 := by
  have hd : Disjoint (remainder n) (modules n) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hrem hm
    obtain ⟨j,hj,hjm⟩:=(modules_mem n (x,y)).mp hm
    have a:=module_bounds j x y hjm
    rcases Finset.mem_union.mp hrem with hf|hc
    · have b:=(perimeter_mem n x y).mp hf
      unfold start at a
      omega
    · obtain ⟨k,hk,hx,hy⟩:=(connectors_mem n x y).mp hc
      omega
  unfold family
  rw [Finset.card_union_of_disjoint hd,remainder_card,modules_card]
  omega

/-- The fixed-width connected full-frame family has unbounded separation
between ordinary and independent domination. All quantifiers refer to
the original graph, not to the auxiliary numerical encoding. -/
theorem connected_family (n : Nat) (hn:1≤n) :
    Frame (family n) 11 (height n) ∧
    (∀ p∈family n, Walk (family n) (0,0) p) ∧
    (family n).card=56*n+22 ∧
    (∃ D : Finset Cell, D⊆block (family n) ∧ dominatesMask (family n) D ∧ D.card≤116*n+46) ∧
    (∀ D : Finset Cell, D⊆block (family n) → dominatesMask (family n) D →
      independent D → 117*n+44-n/2≤D.card) :=
  ⟨family_frame n hn,family_connected n,family_card n,family_upper n,family_lower n⟩

#print axioms connected_family
end PerforatedGridProofConnectedFrame

end
