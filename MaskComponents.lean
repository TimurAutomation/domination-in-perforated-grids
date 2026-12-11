module

public import MaskGap

@[expose] public section

namespace PerforatedGridProofMaskComponents
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofMaskTransfer

/-- Ordinary or independent domination, directly on finite original vertices. -/
def feasible (V D : Finset Cell) (ind : Bool) : Prop :=
  D⊆V ∧ (∀ p∈V, ∃ q∈D,hit p q) ∧ (ind=true → independent D)

def minimum (V : Finset Cell) (ind : Bool) (k : Nat) : Prop :=
  (∃ D : Finset Cell,feasible V D ind ∧ D.card=k) ∧
  (∀ D : Finset Cell,feasible V D ind → k≤D.card)

def separated (V W : Finset Cell) : Prop :=
  ∀ p∈V,∀ q∈W,¬hit p q

theorem hit_sym (p q : Cell) : hit p q ↔ hit q p := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [hit,adjacent,Prod.mk.injEq]
  omega

theorem separated_sym (V W : Finset Cell) (s:separated V W) : separated W V := by
  intro p hp q hq h
  exact s q hq p hp ((hit_sym p q).mp h)

theorem separated_disjoint (V W : Finset Cell) (s:separated V W) : Disjoint V W := by
  rw [Finset.disjoint_left]
  intro p hv hw
  exact s p hv p hw (Or.inl rfl)

theorem restrict_cover (V W D : Finset Cell) (ind : Bool)
    (s:separated V W) (hd:feasible (V∪W) D ind) : feasible V (D∩V) ind := by
  refine ⟨Finset.inter_subset_right,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,h⟩:=hd.2.1 p (Finset.mem_union.mpr (Or.inl hp))
    have hv:q∈V := by
      rcases Finset.mem_union.mp (hd.1 hq) with hv|hw
      · exact hv
      · exact False.elim (s p hp q hw h)
    exact ⟨q,Finset.mem_inter.mpr ⟨hq,hv⟩,h⟩
  · intro hi p hp q hq
    exact hd.2.2 hi p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1

theorem join_cover (V W D E : Finset Cell) (ind : Bool)
    (s:separated V W) (hd:feasible V D ind) (he:feasible W E ind) :
    feasible (V∪W) (D∪E) ind := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact Finset.mem_union.mpr (Or.inl (hd.1 h))
    · exact Finset.mem_union.mpr (Or.inr (he.1 h))
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨q,hq,z⟩:=hd.2.1 p h
      exact ⟨q,Finset.mem_union.mpr (Or.inl hq),z⟩
    · obtain ⟨q,hq,z⟩:=he.2.1 p h
      exact ⟨q,Finset.mem_union.mpr (Or.inr hq),z⟩
  · intro hi p hp q hq a
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact hd.2.2 hi p hp q hq a
    · exact s p (hd.1 hp) q (he.1 hq) (Or.inr a)
    · exact separated_sym V W s p (he.1 hp) q (hd.1 hq) (Or.inr a)
    · exact he.2.2 hi p hp q hq a

theorem card_split (V W D : Finset Cell) (s:separated V W)
    (sub:D⊆V∪W) : (D∩V).card+(D∩W).card=D.card := by
  have eq : (D∩V)∪(D∩W)=D := by
    ext p
    simp only [Finset.mem_union,Finset.mem_inter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      rcases Finset.mem_union.mp (sub h) with z|z
      · exact Or.inl ⟨h,z⟩
      · exact Or.inr ⟨h,z⟩
  have dj:Disjoint (D∩V) (D∩W) := by
    rw [Finset.disjoint_left]
    intro p a b
    exact s p (Finset.mem_inter.mp a).2 p (Finset.mem_inter.mp b).2 (Or.inl rfl)
  rw [←Finset.card_union_of_disjoint dj,eq]

/-- Both domination numbers add over genuinely separated original components. -/
theorem minimum_union (V W : Finset Cell) (ind : Bool) (k l : Nat)
    (s:separated V W) (a:minimum V ind k) (b:minimum W ind l) :
    minimum (V∪W) ind (k+l) := by
  obtain ⟨⟨D,hd,dk⟩,lo⟩:=a
  obtain ⟨⟨E,he,ek⟩,hi⟩:=b
  refine ⟨⟨D∪E,join_cover V W D E ind s hd he,?_⟩,?_⟩
  · have dj:Disjoint D E := by
      rw [Finset.disjoint_left]
      intro p hp hq
      exact s p (hd.1 hp) p (he.1 hq) (Or.inl rfl)
    rw [Finset.card_union_of_disjoint dj,dk,ek]
  · intro C hc
    have a:=lo (C∩V) (restrict_cover V W C ind s hc)
    have hc':feasible (W∪V) C ind := by simpa only [Finset.union_comm] using hc
    have b:=hi (C∩W) (restrict_cover W V C ind (separated_sym V W s) hc')
    have e:=card_split V W C s hc.1
    omega

theorem block_union (H K : Finset Cell) : block (H∪K)=block H∪block K := by
  ext p
  rcases p with ⟨x,y⟩
  simp only [Finset.mem_union,block_mem]
  tauto

/-- The verified minimum strict gap remains under any separated addition
    of an equal-minimum component; equality cannot be restored by framing
    an isolated copy with an equal-minimum perimeter component. -/
theorem strict_gap_union (V W : Finset Cell) (g i k l : Nat)
    (s:separated V W) (a:minimum V false g) (b:minimum V true i)
    (c:minimum W false k) (d:minimum W true l) (h:g<i) (h':k≤l) :
    minimum (V∪W) false (g+k) ∧ minimum (V∪W) true (i+l) ∧ g+k<i+l :=
  ⟨minimum_union V W false g k s a c,minimum_union V W true i l s b d,by omega⟩

#print axioms minimum_union
#print axioms block_union
#print axioms strict_gap_union
end PerforatedGridProofMaskComponents

end
