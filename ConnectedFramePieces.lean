module

public import ConnectedFrameGeometry

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral
set_option maxHeartbeats 60000
set_option linter.all false
set_option maxRecDepth 512

theorem block_mono {A B : Finset Cell} (h:A⊆B) : block A⊆block B := by
  rintro ⟨x,y⟩ hp
  have a:=(block_mem A x y).mp hp
  exact (block_mem B x y).mpr ⟨h a.1,a.2⟩

theorem module_sub (n j : Nat) (hj:j<n) : module j⊆family n := by
  intro p hp
  change p∈remainder n ∪ modules n
  have hm : p∈modules n := (modules_mem n p).mpr ⟨j,hj,hp⟩
  exact Finset.mem_union.mpr (Or.inr hm)
theorem remainder_sub (n : Nat) : remainder n⊆family n := by
  intro p hp
  change p∈remainder n ∪ modules n
  exact Finset.mem_union.mpr (Or.inl hp)

theorem module_fine_bounds (j : Nat) (x y : Int) (hp:(x,y)∈block (module j)) :
    6≤x ∧ x≤26 ∧ 3*start j≤y ∧ y≤3*start j+23 := by
  rw [block_mem] at hp
  have h:=module_bounds j (x/3) (y/3) hp.1
  omega

theorem fine_split (n : Nat) (p : Cell) (hp:p∈block (family n)) :
    p∈block (remainder n) ∨ ∃ j<n,p∈block (module j) := by
  rcases p with ⟨x,y⟩
  rw [block_mem] at hp
  have hc : (x/3,y/3)∈remainder n ∪ modules n := hp.1
  rcases Finset.mem_union.mp hc with h'|h'
  · left
    rw [block_mem]
    exact ⟨h',hp.2⟩
  · obtain ⟨j,hj,hm⟩:=(modules_mem n (x/3,y/3)).mp h'
    right
    refine ⟨j,hj,?_⟩
    rw [block_mem]
    exact ⟨hm,hp.2⟩


end PerforatedGridProofConnectedFrame

end
