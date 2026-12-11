module

public import ConnectedFrameCuts
public import ConnectedFrameCard
public import FrameRelaxedFinal

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim PerforatedGridProofConnectedAssembly
set_option maxHeartbeats 120000
set_option linter.all false
set_option maxRecDepth 2048

attribute [local irreducible] module block

def selected (n : Nat) (D : Finset Cell) (j : Nat) : Finset Cell := D∩block (module j)

theorem selected_lower (n j : Nat) (hj:j<n) (D : Finset Cell)
    (hs:D⊆block (family n)) (hd:dominatesMask (family n) D) (hi:independent D) :
    75≤(selected n D j).card := by
  let A:=selected n D j
  let E:=moved (-6) (-3*start j) A
  have hH:PerforatedGridProofFrameGap.H=PerforatedGridProofFrameADD.H := PerforatedGridProofFrameGap.hEq
  have hsub:E⊆block PerforatedGridProofFrameADD.H := by
    rintro ⟨x,y⟩ hp
    have h:=(moved_mem (-6) (-3*start j) A x y).mp hp
    have hb:=(Finset.mem_inter.mp h).2
    rw [module,moved_block] at hb
    have c:=(moved_mem _ _ _ _ _).mp hb
    rw [←hH]
    have ex : x - -6 - 3*2=x := by omega
    have ey : y - (-3)*start j - 3*start j=y := by omega
    rw [ex,ey] at c
    exact c
  have hdom:dominatesExcept PerforatedGridProofFrameADD.H E PerforatedGridProofFrameADDR.R := by
    rintro ⟨x,y⟩ hp hr
    let p : Cell := move 6 (3*start j) (x,y)
    have hpm:p∈block (module j) := by
      rw [module,moved_block,hH]
      exact Finset.mem_image.mpr ⟨(x,y),hp,rfl⟩
    obtain ⟨⟨u,v⟩,hq,hh⟩:=hd p (block_mono (module_sub n j hj) hpm)
    have hqm:(u,v)∈block (module j) := by
      rcases fine_split n (u,v) (hs hq) with hrem|⟨k,hk,hkm⟩
      · have c:=crossing n j hj (x+6) (y+3*start j) u v hpm hrem hh
        have eq:x=0 ∧ (y=3 ∨ y=4 ∨ y=5) := by omega
        exact False.elim (hr (by simp [PerforatedGridProofFrameADDR.R,Prod.mk.injEq,eq.1,eq.2]))
      · by_cases he:j=k
        · simpa [he] using hkm
        · exact False.elim (no_module_cross j k he p (u,v) hpm hkm hh)
    let q : Cell := (u-6,v-3*start j)
    have hqA:(u,v)∈A := Finset.mem_inter.mpr ⟨hq,hqm⟩
    have hqE:q∈E := by
      apply Finset.mem_image.mpr
      exact ⟨(u,v),hqA,by simp [q,move] <;> omega⟩
    refine ⟨q,hqE,?_⟩
    apply (move_hit 6 (3*start j) (x,y) q).mp
    have he:move 6 (3*start j) q=(u,v) := by simp [q,move] <;> omega
    rw [he]
    exact hh
  have hind:independent E := by
    intro p hp q hq hAdj
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
    have he:adjacent a b := by
      rcases a with ⟨x,y⟩
      rcases b with ⟨u,v⟩
      simp only [move,adjacent] at hAdj ⊢
      omega
    exact hi _ (Finset.mem_inter.mp ha).1 _ (Finset.mem_inter.mp hb).1 he
  have lo:=PerforatedGridProofFrameADDR.lower E hsub hdom (fun _=>hind)
  rw [moved_card] at lo
  exact lo

theorem family_lower (n : Nat) (D : Finset Cell) (hs:D⊆block (family n))
    (hd:dominatesMask (family n) D) (hi:independent D) :
    117*n+44-n/2≤D.card := by
  apply assembly_lower n (remainder n) D (cutPorts n) (selected n D)
    (remainder_card n) (cutPorts_card n) (port_covered_inside n D hs hd)
  · intro j hj
    exact Finset.inter_subset_left
  · intro j hj k hk he
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.disjoint_left.mp (module_disjoint j k he)) (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2
  · intro j hj
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.disjoint_left.mp (module_remainder_disjoint n j hj)) (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2
  · intro j hj
    exact selected_lower n j hj D hs hd hi

#print axioms family_lower
end PerforatedGridProofConnectedFrame

end
