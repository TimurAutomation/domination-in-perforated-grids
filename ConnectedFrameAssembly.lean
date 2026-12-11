module

public import Generalization

@[expose] public section

namespace PerforatedGridProofConnectedAssembly
open PerforatedGridProofGeometry PerforatedGridProofGeneral

/-- Ports not in X must be dominated by D inside S. External help on X
is unrestricted. This is the existing connected-family counting argument. -/
theorem remainder_bound (S D X : Finset Cell) (hs : D⊆block S)
    (hc : ∀ p∈maskPorts S, p∉X → ∃ q∈D, hit p q) :
    4*S.card ≤ 2*D.card+X.card := by
  classical
  have a : (maskPorts S).card ≤
      (∑ p ∈ maskPorts S, (hitNeighbors D p).card) +
      (∑ p ∈ maskPorts S, if p∈X then (1:Nat) else 0) := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ p ∈ maskPorts S, (1:Nat) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases hx : p∈X
        · simp [hx]
        · obtain ⟨q,hq,hh⟩:=hc p hp hx
          have hpos := Finset.card_pos.mpr ⟨q,(hitNeighbors_mem D p q).mpr ⟨hq,hh⟩⟩
          simp only [if_neg hx,Nat.add_zero]
          exact hpos
  have b : (∑ p ∈ maskPorts S, if p∈X then (1:Nat) else 0) ≤ X.card := by
    rw [←card_filter_indicator]
    apply Finset.card_le_card
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have c : (∑ q ∈ D, (maskPortNeighbors S q).card) ≤ 2*D.card := by
    calc
      _ ≤ ∑ q ∈ D, (2:Nat) := Finset.sum_le_sum (fun q hq=>mask_degree_le_two S q (hs hq))
      _ = _ := by simp [Nat.mul_comm]
  rw [mask_incidence,maskPorts_card] at a
  omega

/-- Count a disjoint list of selected-vertex sets, all contained in D. -/
theorem sum_disjoint_cards_le (n : Nat) (A : Nat→Finset Cell) (D : Finset Cell)
    (hs : ∀ j<n, A j⊆D)
    (hd : ∀ j<n, ∀ k<n, j≠k → Disjoint (A j) (A k)) :
    (∑ j ∈ Finset.range n, (A j).card) ≤ D.card := by
  classical
  induction n generalizing D with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : A n⊆D := hs n (by omega)
    have hsub : ∀ j<n, A j⊆D\A n := by
      intro j hj p hp
      apply Finset.mem_sdiff.mpr
      refine ⟨hs j (by omega) hp,?_⟩
      intro hpn
      exact (Finset.disjoint_left.mp (hd j (by omega) n (by omega) (by omega))) hp hpn
    have hdis : ∀ j<n, ∀ k<n, j≠k → Disjoint (A j) (A k) := by
      intro j hj k hk he
      exact hd j (by omega) k (by omega) he
    have hb := ih (D\A n) hsub hdis
    rw [Finset.card_sdiff_of_subset hn] at hb
    have hle := Finset.card_le_card hn
    omega

/-- Assemble the proved local lower bounds and the port count. The explicit
geometric construction supplies the disjoint pieces and cut set. -/
theorem assembly_lower (n : Nat) (S D X : Finset Cell) (A : Nat→Finset Cell)
    (hS : S.card=21*n+22) (hX : X.card≤n)
    (hc : ∀ p∈maskPorts S, p∉X → ∃ q∈D∩block S, hit p q)
    (hs : ∀ j<n, A j⊆D)
    (hdis : ∀ j<n, ∀ k<n, j≠k → Disjoint (A j) (A k))
    (hsep : ∀ j<n, Disjoint (A j) (D∩block S))
    (hloc : ∀ j<n, 75≤(A j).card) :
    117*n+44-n/2 ≤ D.card := by
  classical
  let Q := D∩block S
  have hQ : Q⊆D := Finset.inter_subset_left
  have hrem := remainder_bound S Q X Finset.inter_subset_right hc
  have hsub : ∀ j<n, A j⊆D\Q := by
    intro j hj p hp
    exact Finset.mem_sdiff.mpr ⟨hs j hj hp,fun hq=>(Finset.disjoint_left.mp (hsep j hj)) hp hq⟩
  have htotal := sum_disjoint_cards_le n A (D\Q) hsub hdis
  have hmod : 75*n ≤ ∑ j ∈ Finset.range n, (A j).card := by
    calc
      _ = ∑ j ∈ Finset.range n, (75:Nat) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun j hj=>hloc j (Finset.mem_range.mp hj))
  rw [Finset.card_sdiff_of_subset hQ] at htotal
  have hQc := Finset.card_le_card hQ
  omega

#print axioms remainder_bound
#print axioms assembly_lower
end PerforatedGridProofConnectedAssembly

end
