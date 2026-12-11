module

public import ConnectedFramePieces
public import ConnectedFrameCard

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral
set_option maxHeartbeats 60000
set_option linter.all false
set_option maxRecDepth 512

theorem perimeter_sources (n : Nat) : sources (perimeter n)={(0,0)} := by
  ext p
  rcases p with ⟨x,y⟩
  rw [sources_mem,Finset.mem_singleton]
  simp only [perimeter_mem,Prod.mk.injEq]
  omega

theorem perimeter_sinks (n : Nat) :
    sinks (perimeter n)={(10,10*(n:Int)+1)} := by
  ext p
  rcases p with ⟨x,y⟩
  rw [sinks_mem,Finset.mem_singleton]
  simp only [perimeter_mem,Prod.mk.injEq]
  omega

theorem perimeter_cover_card (n : Nat) :
    (coverMask (perimeter n)).card=40*n+46 := by
  rw [coverMask_card,perimeter_sources,perimeter_sinks,perimeter_card]
  simp
  omega

def moduleWitness (j : Nat) : Finset Cell :=
  moved 6 (3*start j) PerforatedGridProofFrameGap.ordinary
def allWitness (n : Nat) : Finset Cell :=
  (Finset.range n).biUnion moduleWitness
noncomputable def witness (n : Nat) : Finset Cell :=
  (coverMask (perimeter n) ∪ layer (connectors n) diagonalOffsets) ∪ allWitness n

theorem moved_mono (a b : Int) (A B : Finset Cell) (h:A⊆B) :
    moved a b A⊆moved a b B := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨q,hq,rfl⟩
  exact Finset.mem_image.mpr ⟨q,h hq,rfl⟩

theorem moved_dom (a b : Int) (H D : Finset Cell) (h:dominatesMask H D) :
    dominatesMask (moved a b H) (moved (3*a) (3*b) D) := by
  intro p hp
  rw [moved_block] at hp
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨r,hr,hh⟩:=h q hq
  exact ⟨move (3*a) (3*b) r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,
    (move_hit (3*a) (3*b) q r).mpr hh⟩

theorem moduleWitness_sub (j : Nat) : moduleWitness j⊆block (module j) := by
  rw [moduleWitness,module,moved_block]
  exact moved_mono 6 (3*start j) PerforatedGridProofFrameGap.ordinary (block PerforatedGridProofFrameGap.H) PerforatedGridProofFrameGap.ordinary_witness.1

theorem moduleWitness_dom (j : Nat) : dominatesMask (module j) (moduleWitness j) := by
  unfold module moduleWitness
  exact moved_dom 2 (start j) PerforatedGridProofFrameGap.H PerforatedGridProofFrameGap.ordinary PerforatedGridProofFrameGap.ordinary_witness.2.1

theorem perimeter_sub (n : Nat) : perimeter n⊆family n :=
  Finset.subset_union_left.trans (remainder_sub n)
theorem connectors_sub (n : Nat) : connectors n⊆family n :=
  Finset.subset_union_right.trans (remainder_sub n)

attribute [local irreducible] module moduleWitness block

theorem witness_subset (n : Nat) : witness n⊆block (family n) := by
  rintro ⟨x,y⟩ hp
  simp only [witness,Finset.mem_union,allWitness,Finset.mem_biUnion,Finset.mem_range] at hp
  rcases hp with (hf|hc)|⟨j,hj,hjmem⟩
  · exact block_mono (perimeter_sub n) (coverMask_subset _ hf)
  · have h:=(layer_mem _ _ diagonal_bounded x y).mp hc
    have hr:=h.2
    simp only [diagonalOffsets,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hr
    rw [block_mem]
    exact ⟨connectors_sub n h.1,by omega⟩
  · have h : (x,y)∈block (module j) := moduleWitness_sub j hjmem
    exact block_mono (module_sub n j hj) h

theorem witness_card (n : Nat) : (witness n).card≤116*n+46 := by
  classical
  have hm : (allWitness n).card≤74*n := by
    unfold allWitness
    calc
      _ ≤ ∑ j ∈ Finset.range n, (moduleWitness j).card := Finset.card_biUnion_le
      _ = 74*n := by simp [moduleWitness,moved_card,PerforatedGridProofFrameGap.ordinary_witness.2.2,Nat.mul_comm]
  have hc : (layer (connectors n) diagonalOffsets).card=2*n := by
    rw [layer_card _ _ diagonal_bounded,connectors_card]
    have h:diagonalOffsets.card=2 := by decide
    rw [h]
    omega
  unfold witness
  have a:=Finset.card_union_le (coverMask (perimeter n) ∪ layer (connectors n) diagonalOffsets) (allWitness n)
  have b:=Finset.card_union_le (coverMask (perimeter n)) (layer (connectors n) diagonalOffsets)
  rw [perimeter_cover_card,hc] at b
  omega

attribute [local semireducible] module moduleWitness block

theorem connector_hit (x y b : Int) (hx:3≤x ∧ x≤5) (hy:b≤y ∧ y≤b+2)
    (hr:¬(x=4 ∧ y=b+1)) :
    hit (x,y) (3,b+2) ∨ hit (x,y) (5,b) ∨ hit (x,y) (2,b) ∨ hit (x,y) (6,b+2) := by
  simp only [hit,adjacent,Prod.mk.injEq]
  omega

theorem connector_dom (n j : Nat) (hj:j<n) (x y : Int)
    (hx:x/3=1) (hy:y/3=start j+1) (hr:¬(x%3=1 ∧ y%3=1)) :
    ∃ q∈witness n,hit (x,y) q := by
  let b:=3*start j+3
  have hconn:(1,start j+1)∈connectors n := (connectors_mem n _ _).mpr ⟨j,hj,rfl,rfl⟩
  have hA:(3,b+2)∈layer (connectors n) diagonalOffsets := by
    apply (layer_mem _ _ diagonal_bounded _ _).mpr
    have ex:(3:Int)/3=1 := by decide
    have ey:(b+2)/3=start j+1 := by dsimp [b]; omega
    refine ⟨by rw [ex,ey]; exact hconn,?_⟩
    have r:(b+2)%3=2 := by dsimp [b]; omega
    rw [r]
    decide
  have hB:(5,b)∈layer (connectors n) diagonalOffsets := by
    apply (layer_mem _ _ diagonal_bounded _ _).mpr
    have ex:(5:Int)/3=1 := by decide
    have ey:b/3=start j+1 := by dsimp [b]; omega
    refine ⟨by rw [ex,ey]; exact hconn,?_⟩
    have r:b%3=0 := by dsimp [b]; omega
    rw [r]
    decide
  have hL:(2,b)∈coverMask (perimeter n) := by
    apply diag_in
    · have e:b/3=start j+1 := by dsimp [b]; omega
      change ((0:Int),b/3)∈perimeter n
      rw [e]
      apply (perimeter_mem n _ _).mpr
      unfold start
      omega
    · right
      exact ⟨by decide,by dsimp [b]; omega⟩
  have hR:(6,b+2)∈allWitness n := by
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr hj,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(0,5),by simp [PerforatedGridProofFrameGap.ordinary],?_⟩
    simp [move,b] <;> omega
  have hx' : 3≤x ∧ x≤5 := by omega
  have hy' : b≤y ∧ y≤b+2 := by dsimp [b]; omega
  have hr' : ¬(x=4 ∧ y=b+1) := by
    intro h
    apply hr
    obtain ⟨he,hf⟩:=h
    rw [he,hf]
    dsimp [b]
    omega
  have hhit := connector_hit x y b hx' hy' hr'
  rcases hhit with hh|hh|hh|hh
  · exact ⟨_,Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hA))),hh⟩
  · exact ⟨_,Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hB))),hh⟩
  · exact ⟨_,Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hL))),hh⟩
  · exact ⟨_,Finset.mem_union.mpr (Or.inr hR),hh⟩

attribute [local irreducible] module moduleWitness block

theorem witness_dom (n : Nat) : dominatesMask (family n) (witness n) := by
  rintro ⟨x,y⟩ hp
  rcases fine_split n (x,y) hp with hrem|⟨j,hj,hm⟩
  · rw [block_mem] at hrem
    have h:=hrem
    rcases Finset.mem_union.mp h.1 with hf|hc
    · have hfp : (x,y)∈block (perimeter n) := by rw [block_mem]; exact ⟨hf,h.2⟩
      obtain ⟨q,hq,hh⟩:=coverMask_dominates (perimeter n) (x,y) hfp
      exact ⟨q,Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq))),hh⟩
    · obtain ⟨j,hj,hx,hy⟩:=(connectors_mem n _ _).mp hc
      exact connector_dom n j hj x y hx hy h.2
  · have hd : dominatesMask (module j) (moduleWitness j) := moduleWitness_dom j
    obtain ⟨q,hq,hh⟩:=hd (x,y) hm
    have hqa:q∈allWitness n := Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,hq⟩
    exact ⟨q,Finset.mem_union.mpr (Or.inr hqa),hh⟩

attribute [local semireducible] module moduleWitness block

theorem family_upper (n : Nat) : ∃ D : Finset Cell,D⊆block (family n) ∧
    dominatesMask (family n) D ∧ D.card≤116*n+46 :=
  ⟨witness n,witness_subset n,witness_dom n,witness_card n⟩

#print axioms family_upper
end PerforatedGridProofConnectedFrame

end
