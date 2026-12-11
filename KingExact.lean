module

public import KingPattern
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace PerforatedGridProofKing
open PerforatedGridProofGeometry

def outerPair : Finset Cell := {(0,1),(2,1)}

theorem outerPair_card : outerPair.card=2 := by decide
theorem outerPair_subset : outerPair⊆V 1 := by
  intro p hp
  simp [outerPair] at hp
  rcases hp with rfl|rfl <;> exact (V_mem _ _ _).mpr (by decide)

theorem outerPair_dom : dom 1 outerPair := by
  intro p hp
  have v:=(V_mem 1 p.1 p.2).mp hp
  by_cases x:p.1≤1
  · refine ⟨(0,1),by simp [outerPair],?_⟩
    unfold near close
    dsimp
    omega
  · refine ⟨(2,1),by simp [outerPair],?_⟩
    unfold near close
    dsimp
    omega

theorem outerPair_indep : indep outerPair := by
  intro p hp q hq neq n
  simp [outerPair] at hp hq
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
  · exact neq rfl
  · have e:=n.1
    unfold close at e
    simp at e
  · have e:=n.1
    unfold close at e
    simp at e
  · exact neq rfl

theorem one_case (D : Finset Cell) (sub:D⊆V 1) (hd:dom 1 D) (card:D.card=2) :
    D=pattern 1 0 ∨ D=outerPair := by
  by_cases middle:∀ p∈D,p.1=1
  · obtain ⟨k,hk,e⟩:=middle_pattern 1 (by decide) D sub hd middle (by omega)
    have z:k=0 := by omega
    exact Or.inl (z ▸ e)
  · push_neg at middle
    obtain ⟨p,hp,ne⟩:=middle
    have v:=(V_mem 1 p.1 p.2).mp (sub hp)
    have x:p.1=0 ∨ p.1=2 := by omega
    have nomid : ∀ q∈D,q.1≠1 := by
      rcases x with e|e
      · have no:p∉side D 2 := by
          intro m
          have a:=(Finset.mem_filter.mp m).2
          unfold close at a
          omega
        have lt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨side_subset D 2,fun eq=>no (eq.symm ▸ hp)⟩)
        have l:=side_lower 1 D hd 2 (Or.inr rfl)
        intro q hq eq
        exact side_tight_no_middle 1 D sub hd 2 (Or.inr rfl) (by omega)
          q (middle_eligible 1 D sub q hq eq 2 (Or.inr rfl)) eq
      · have no:p∉side D 0 := by
          intro m
          have a:=(Finset.mem_filter.mp m).2
          unfold close at a
          omega
        have lt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨side_subset D 0,fun eq=>no (eq.symm ▸ hp)⟩)
        have l:=side_lower 1 D hd 0 (Or.inl rfl)
        intro q hq eq
        exact side_tight_no_middle 1 D sub hd 0 (Or.inl rfl) (by omega)
          q (middle_eligible 1 D sub q hq eq 0 (Or.inl rfl)) eq
    have dis : Disjoint (side D 0) (side D 2) := by
      apply Finset.disjoint_left.mpr
      intro q a b
      have ha:=(Finset.mem_filter.mp a).2
      have hb:=(Finset.mem_filter.mp b).2
      unfold close at ha hb
      exact nomid q (Finset.mem_filter.mp a).1 (by omega)
    have u:=Finset.card_le_card (Finset.union_subset (side_subset D 0) (side_subset D 2))
    rw [Finset.card_union_of_disjoint dis] at u
    have l:=side_lower 1 D hd 0 (Or.inl rfl)
    have r:=side_lower 1 D hd 2 (Or.inr rfl)
    have le:(side D 0).card=1 := by omega
    have re:(side D 2).card=1 := by omega
    right
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      have b:=(V_mem 1 q.1 q.2).mp (sub hq)
      have n:=nomid q hq
      have x:q.1=0 ∨ q.1=2 := by omega
      rcases x with a|a
      · have m:q∈side D 0 := Finset.mem_filter.mpr ⟨hq,by unfold close; omega⟩
        obtain ⟨j,hj,y⟩:=side_tight_all 1 D hd 0 (Or.inl rfl) le q m
        have e:q=(0,1) := by apply Prod.ext <;> simp <;> omega
        rw [e]
        simp [outerPair]
      · have m:q∈side D 2 := Finset.mem_filter.mpr ⟨hq,by unfold close; omega⟩
        obtain ⟨j,hj,y⟩:=side_tight_all 1 D hd 2 (Or.inr rfl) re q m
        have e:q=(2,1) := by apply Prod.ext <;> simp <;> omega
        rw [e]
        simp [outerPair]
    · rw [card,outerPair_card]

theorem pattern_inj (h : Nat) : Function.Injective (pattern h) := by
  intro a b e
  have x:early a∈pattern h a := (pattern_early _ _ _).mpr (by omega)
  have y:early b∈pattern h b := (pattern_early _ _ _).mpr (by omega)
  rw [e] at x
  rw [←e] at y
  have z: a≤b := (pattern_early _ _ _).mp x
  have zz: b≤a := (pattern_early _ _ _).mp y
  omega

open Classical in
noncomputable def minima (h : Nat) : Finset (Finset Cell) :=
  (V h).powerset.filter (fun D=>dom h D ∧ D.card=h+1)

theorem minima_mem (h : Nat) (D : Finset Cell) :
    D∈minima h ↔ D⊆V h ∧ dom h D ∧ D.card=h+1 := by
  classical
  simp [minima, and_assoc]

theorem minima_large (h : Nat) (hh:2≤h) :
    minima h=(Finset.range h).image (pattern h) := by
  ext D
  rw [minima_mem,Finset.mem_image]
  constructor
  · rintro ⟨sub,hd,c⟩
    obtain ⟨k,hk,eq⟩:=middle_pattern h (by omega) D sub hd (minimum_middle h hh D sub hd c) c
    exact ⟨k,Finset.mem_range.mpr hk,eq.symm⟩
  · rintro ⟨k,hk,rfl⟩
    have b:=Finset.mem_range.mp hk
    exact ⟨pattern_subset h k b,pattern_dom h k b,pattern_card h k b⟩

theorem minima_one : minima 1={pattern 1 0,outerPair} := by
  ext D
  rw [minima_mem]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨sub,hd,c⟩
    exact one_case D sub hd (by omega)
  · rintro (rfl|rfl)
    · exact ⟨pattern_subset 1 0 (by decide),pattern_dom 1 0 (by decide),pattern_card 1 0 (by decide)⟩
    · exact ⟨outerPair_subset,outerPair_dom,outerPair_card⟩

theorem minima_count (h : Nat) (hh:0<h) : (minima h).card=max 2 h := by
  by_cases e:h=1
  · subst h
    rw [minima_one]
    have ne:pattern 1 0≠outerPair := by
      intro eq
      have m:early 0∈pattern 1 0 := (pattern_early _ _ _).mpr (by decide)
      rw [eq] at m
      simp [outerPair,early] at m
    simp [ne]
  · have b:2≤h := by omega
    rw [minima_large h b,Finset.card_image_of_injective _ (pattern_inj h),Finset.card_range,max_eq_right b]

theorem minima_independent (h : Nat) (hh:0<h) (D : Finset Cell) (hd:D∈minima h) : indep D := by
  by_cases e:h=1
  · subst h
    rw [minima_one] at hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact pattern_indep _ _
    · exact outerPair_indep
  · rw [minima_large h (by omega)] at hd
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hd
    exact pattern_indep _ _

/-- Both minima are h+1; every optimum is independent; count max 2 h. -/
theorem exact_king (h : Nat) (hh:0<h) :
    (∃ D : Finset Cell,D⊆V h ∧ dom h D ∧ indep D ∧ D.card=h+1) ∧
    (∀ D : Finset Cell,D⊆V h → dom h D → h+1≤D.card) ∧
    (∀ D∈minima h,indep D) ∧ (minima h).card=max 2 h := by
  exact ⟨⟨pattern h 0,pattern_subset h 0 hh,pattern_dom h 0 hh,pattern_indep _ _,pattern_card h 0 hh⟩,
    fun D s d=>king_lower h hh D s d,fun D d=>minima_independent h hh D d,minima_count h hh⟩

#print axioms minima_one
#print axioms minima_count
#print axioms exact_king
end PerforatedGridProofKing

end
