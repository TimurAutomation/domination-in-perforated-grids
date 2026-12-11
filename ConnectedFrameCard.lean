module

public import ConnectedFrameGeometry

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim PerforatedGridProofConnectedAssembly
set_option maxHeartbeats 250000
set_option maxRecDepth 8192

theorem row_card (y : Int) : (row y).card=9 := by
  unfold row
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simp only [Prod.mk.injEq] at h
    omega
theorem col_card (n : Nat) (x : Int) : (col n x).card=height n := by
  unfold col
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simp only [Prod.mk.injEq] at h
    omega

theorem perimeter_card (n : Nat) : (perimeter n).card=20*n+22 := by
  have h1 : Disjoint (col n 0) (col n 10) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h k
    have a:=(col_mem n x y 0).mp h
    have b:=(col_mem n x y 10).mp k
    omega
  have h2 : Disjoint (row 0) (row (height n-1 : Nat)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h k
    have a:=(row_mem x y 0).mp h
    have b:=(row_mem x y (height n-1 : Nat)).mp k
    unfold height at b
    omega
  have h3 : Disjoint (col n 0 ∪ col n 10) (row 0 ∪ row (height n-1 : Nat)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h k
    rcases Finset.mem_union.mp h with h|h <;> rcases Finset.mem_union.mp k with k|k
    all_goals
      first
      | have a:=(col_mem n x y 0).mp h
        first | have b:=(row_mem x y 0).mp k; omega | have b:=(row_mem x y (height n-1 : Nat)).mp k; omega
      | have a:=(col_mem n x y 10).mp h
        first | have b:=(row_mem x y 0).mp k; omega | have b:=(row_mem x y (height n-1 : Nat)).mp k; omega
  unfold perimeter
  rw [Finset.card_union_of_disjoint h3,Finset.card_union_of_disjoint h1,Finset.card_union_of_disjoint h2,col_card,col_card,row_card,row_card]
  unfold height
  omega

theorem connectors_card (n : Nat) : (connectors n).card=n := by
  unfold connectors
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simp only [Prod.mk.injEq,start] at h
    omega

theorem remainder_card (n : Nat) : (remainder n).card=21*n+22 := by
  have hd:Disjoint (perimeter n) (connectors n) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hf hc
    have a:=(perimeter_mem n x y).mp hf
    obtain ⟨j,hj,hx,hy⟩:=(connectors_mem n x y).mp hc
    unfold start at hy
    omega
  unfold remainder
  rw [Finset.card_union_of_disjoint hd,perimeter_card,connectors_card]
  omega


end PerforatedGridProofConnectedFrame

end
