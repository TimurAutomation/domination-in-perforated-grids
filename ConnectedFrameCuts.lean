module

public import ConnectedFramePieces

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral
set_option maxHeartbeats 60000
set_option maxRecDepth 512
set_option linter.all false

attribute [local irreducible] module block

theorem module_disjoint (j k : Nat) (hne:j≠k) :
    Disjoint (block (module j)) (block (module k)) := by
  rw [Finset.disjoint_left]
  rintro ⟨x,y⟩ hp hq
  have a:=module_fine_bounds j x y hp
  have b:=module_fine_bounds k x y hq
  unfold start at a b
  omega

theorem perimeter_fine_side (n : Nat) (u v : Int) (hf:(u/3,v/3)∈perimeter n) :
    u≤2 ∨ 30≤u ∨ v≤2 ∨ 30*(n:Int)+3≤v := by
  have b:=(perimeter_mem n (u/3) (v/3)).mp hf
  rcases b.2.2.2.2 with h|h|h|h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem connector_fine_bounds (n : Nat) (u v : Int) (hc:(u/3,v/3)∈connectors n) :
    ∃ k<n,3≤u ∧ u≤5 ∧ 3*start k+3≤v ∧ v≤3*start k+5 := by
  obtain ⟨k,hk,hx,hy⟩:=(connectors_mem n (u/3) (v/3)).mp hc
  exact ⟨k,hk,by omega,by omega,by omega,by omega⟩

theorem module_remainder_disjoint (n j : Nat) (hj:j<n) :
    Disjoint (block (module j)) (block (remainder n)) := by
  rw [Finset.disjoint_left]
  rintro ⟨x,y⟩ hp hq
  have a:=module_fine_bounds j x y hp
  rw [block_mem] at hq
  have h := hq.1
  change (x/3,y/3)∈perimeter n ∪ connectors n at h
  rcases Finset.mem_union.mp h with hf|hc
  · have b:=perimeter_fine_side n x y hf
    try clear hp hq hf
    unfold start at a
    omega
  · obtain ⟨k,hk,b⟩:=connector_fine_bounds n x y hc
    omega

/-- Only the east face of a connector can hit the west face of a module. -/
theorem crossing (n j : Nat) (hj:j<n) (x y u v : Int)
    (hp:(x,y)∈block (module j)) (hq:(u,v)∈block (remainder n))
    (hh:hit (x,y) (u,v)) :
    x=6 ∧ u=5 ∧ y=v ∧ 3*start j+3≤y ∧ y≤3*start j+5 := by
  have a:=module_fine_bounds j x y hp
  rw [block_mem] at hq
  have h := hq.1
  change (u/3,v/3)∈perimeter n ∪ connectors n at h
  simp only [hit,adjacent,Prod.mk.injEq] at hh
  rcases Finset.mem_union.mp h with hf|hc
  · have b:=perimeter_fine_side n u v hf
    try clear hp hq hf
    unfold start at a
    omega
  · obtain ⟨k,hk,b⟩:=connector_fine_bounds n u v hc
    try clear hp hq hc
    unfold start at a b ⊢
    omega

theorem no_module_cross (j k : Nat) (hne:j≠k) (p q : Cell)
    (hp:p∈block (module j)) (hq:q∈block (module k)) : ¬hit p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  have a:=module_fine_bounds j x y hp
  have b:=module_fine_bounds k u v hq
  unfold start at a b
  simp only [hit,adjacent,Prod.mk.injEq]
  omega

def cutPorts (n : Nat) : Finset Cell :=
  (Finset.range n).image (fun j => (5,3*start j+4))

theorem cutPorts_card (n : Nat) : (cutPorts n).card≤n := by
  unfold cutPorts
  exact (Finset.card_image_le).trans (by simp)

theorem port_covered_inside (n : Nat) (D : Finset Cell)
    (hs:D⊆block (family n)) (hd:dominatesMask (family n) D) :
    ∀ p∈maskPorts (remainder n),p∉cutPorts n →
      ∃ q∈D∩block (remainder n),hit p q := by
  rintro ⟨x,y⟩ hp hx
  have hpb : (x,y)∈block (remainder n) := maskPorts_subset (remainder n) hp
  have hpf : (x,y)∈block (family n) := block_mono (remainder_sub n) hpb
  obtain ⟨⟨u,v⟩,hq,hh⟩:=hd (x,y) hpf
  rcases fine_split n (u,v) (hs hq) with hq'|⟨j,hj,hq'⟩
  · exact ⟨(u,v),Finset.mem_inter.mpr ⟨hq,hq'⟩,hh⟩
  · have h:=crossing n j hj u v x y hq' hpb (by simp only [hit,adjacent,Prod.mk.injEq] at hh ⊢; omega)
    rw [maskPorts_mem] at hp
    have hr:=hp.2
    unfold portResid at hr
    have eq:(x,y)=(5,3*start j+4) := by
      simp only [Prod.mk.injEq]
      omega
    exact False.elim (hx (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,eq.symm⟩))


end PerforatedGridProofConnectedFrame

end
