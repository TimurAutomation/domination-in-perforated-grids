module

public import KingStructure

@[expose] public section

namespace PerforatedGridProofKing
open PerforatedGridProofGeometry

def pattern (h k : Nat) : Finset Cell :=
  ((Finset.range (k+1)).image early) ∪ (((Finset.range h) \ Finset.range k).image late)

theorem pattern_mem (h k : Nat) (p : Cell) :
    p∈pattern h k ↔ (∃ j≤k,early j=p) ∨ (∃ j<h,k≤j ∧ late j=p) := by
  simp only [pattern,Finset.mem_union,Finset.mem_image,Finset.mem_range,Finset.mem_sdiff]
  constructor
  · rintro (⟨j,hj,e⟩|⟨j,⟨hj,hk⟩,e⟩)
    · exact Or.inl ⟨j,by omega,e⟩
    · exact Or.inr ⟨j,hj,by omega,e⟩
  · rintro (⟨j,hj,e⟩|⟨j,hj,hk,e⟩)
    · exact Or.inl ⟨j,by omega,e⟩
    · exact Or.inr ⟨j,⟨hj,by omega⟩,e⟩

theorem pattern_early (h k j : Nat) : early j∈pattern h k ↔ j≤k := by
  rw [pattern_mem]
  constructor
  · rintro (⟨i,hi,e⟩|⟨i,hi,hk,e⟩)
    · have z:=early_inj e
      omega
    · exact False.elim (early_ne_late j i e.symm)
  · intro hj
    exact Or.inl ⟨j,hj,rfl⟩

theorem pattern_late (h k j : Nat) : late j∈pattern h k ↔ j<h ∧ k≤j := by
  rw [pattern_mem]
  constructor
  · rintro (⟨i,hi,e⟩|⟨i,hi,hk,e⟩)
    · exact False.elim (early_ne_late i j e)
    · have z:=late_inj e
      omega
  · rintro ⟨hj,hk⟩
    exact Or.inr ⟨j,hj,hk,rfl⟩

theorem pattern_card (h k : Nat) (hk:k<h) : (pattern h k).card=h+1 := by
  have d : Disjoint ((Finset.range (k+1)).image early)
      (((Finset.range h) \ Finset.range k).image late) := by
    apply Finset.disjoint_left.mpr
    intro p a b
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp a
    obtain ⟨j,hj,e⟩:=Finset.mem_image.mp b
    exact early_ne_late i j e.symm
  unfold pattern
  rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ early_inj,
    Finset.card_image_of_injective _ late_inj,Finset.card_range]
  have sub:Finset.range k ⊆ Finset.range h := by
    intro i hi
    exact Finset.mem_range.mpr (by have z:=Finset.mem_range.mp hi; omega)
  rw [Finset.card_sdiff_of_subset sub,Finset.card_range,Finset.card_range]
  omega

theorem pattern_subset (h k : Nat) (hk:k<h) : pattern h k⊆V h := by
  intro p hp
  rcases (pattern_mem _ _ _).mp hp with ⟨j,hj,rfl⟩|⟨j,hj,_,rfl⟩
  · apply (V_mem _ _ _).mpr
    omega
  · apply (V_mem _ _ _).mpr
    omega

theorem pattern_dom (h k : Nat) (hk:k<h) : dom h (pattern h k) := by
  intro p hp
  have v:=(V_mem h p.1 p.2).mp hp
  let j:Nat := (p.2/3).toNat
  have jc:(j:Int)=p.2/3 := by dsimp [j]; omega
  have hj:j<h := by omega
  by_cases a:j≤k
  · by_cases r:p.2%3≤1
    · refine ⟨early j,(pattern_early _ _ _).mpr a,?_⟩
      unfold near close early
      dsimp
      omega
    · by_cases e:j=k
      · refine ⟨late j,(pattern_late _ _ _).mpr ⟨hj,by omega⟩,?_⟩
        unfold near close late
        dsimp
        omega
      · refine ⟨early (j+1),(pattern_early _ _ _).mpr (by omega),?_⟩
        unfold near close early
        dsimp
        omega
  · by_cases r:1≤p.2%3
    · refine ⟨late j,(pattern_late _ _ _).mpr ⟨hj,by omega⟩,?_⟩
      unfold near close late
      dsimp
      omega
    · refine ⟨late (j-1),(pattern_late _ _ _).mpr ⟨by omega,by omega⟩,?_⟩
      unfold near close late
      dsimp
      omega

theorem pattern_indep (h k : Nat) : indep (pattern h k) := by
  intro p hp q hq neq n
  rcases (pattern_mem _ _ _).mp hp with ⟨i,hi,rfl⟩|⟨i,hi,ki,rfl⟩ <;>
  rcases (pattern_mem _ _ _).mp hq with ⟨j,hj,rfl⟩|⟨j,hj,kj,rfl⟩
  all_goals
    have z:=n.2
    simp only [close,early,late,Prod.snd] at z
  · have e:i=j := by omega
    exact neq (congrArg early e)
  · omega
  · omega
  · have e:i=j := by omega
    exact neq (congrArg late e)

theorem early_first (h : Nat) (hh:0<h) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (mid:∀ p∈D,p.1=1) : early 0∈D := by
  have p:(0,0)∈V h := (V_mem _ _ _).mpr (by omega)
  obtain ⟨q,hq,n⟩:=hd _ p
  have x:=mid q hq
  have v:=(V_mem h q.1 q.2).mp (sub hq)
  have a:=n.2
  unfold close at a
  dsimp at a
  have eq:q=early 0 := by apply Prod.ext <;> simp [early] <;> omega
  exact eq ▸ hq

theorem late_last (h : Nat) (hh:0<h) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (mid:∀ p∈D,p.1=1) : late (h-1)∈D := by
  have p:(0,3*(h:Int)-1)∈V h := (V_mem _ _ _).mpr (by omega)
  obtain ⟨q,hq,n⟩:=hd _ p
  have x:=mid q hq
  have v:=(V_mem h q.1 q.2).mp (sub hq)
  have a:=n.2
  unfold close at a
  dsimp at a
  have eq:q=late (h-1) := by apply Prod.ext <;> simp [late] <;> omega
  exact eq ▸ hq

theorem early_next (h : Nat) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (mid:∀ p∈D,p.1=1) (j : Nat) (hj:j+1<h) (no:late j∉D) : early (j+1)∈D := by
  have p:(0,3*(j:Int)+2)∈V h := (V_mem _ _ _).mpr (by omega)
  obtain ⟨q,hq,n⟩:=hd _ p
  have x:=mid q hq
  have v:=(V_mem h q.1 q.2).mp (sub hq)
  have a:=n.2
  unfold close at a
  dsimp at a
  have eq:q=late j ∨ q=early (j+1) := by
    simp only [early,late,Prod.ext_iff]
    push_cast
    omega
  rcases eq with e|e
  · exact False.elim (no (e ▸ hq))
  · exact e ▸ hq

theorem late_prev (h : Nat) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (mid:∀ p∈D,p.1=1) (j : Nat) (hj:j+1<h) (no:early (j+1)∉D) : late j∈D := by
  have p:(0,3*((j+1:Nat):Int))∈V h := (V_mem _ _ _).mpr (by omega)
  obtain ⟨q,hq,n⟩:=hd _ p
  have x:=mid q hq
  have v:=(V_mem h q.1 q.2).mp (sub hq)
  have a:=n.2
  unfold close at a
  dsimp at a
  have eq:q=late j ∨ q=early (j+1) := by
    simp only [early,late,Prod.ext_iff]
    push_cast at *
    omega
  rcases eq with e|e
  · exact e ▸ hq
  · exact False.elim (no (e ▸ hq))

theorem middle_pattern (h : Nat) (hh:0<h) (D : Finset Cell) (sub:D⊆V h)
    (hd:dom h D) (mid:∀ p∈D,p.1=1) (card:D.card=h+1) :
    ∃ k<h,D=pattern h k := by
  obtain ⟨k,hk,one⟩:=one_double h D sub hd mid card
  have uniq (j : Nat) (hj:j<h) (a:early j∈D) (b:late j∈D) : j=k := by
    have m:j∈earlyIdx h D ∩ lateIdx h D := Finset.mem_inter.mpr
      ⟨(early_mem _ _ _).mpr ⟨hj,a⟩,(late_mem _ _ _).mpr ⟨hj,b⟩⟩
    rw [one] at m
    exact Finset.mem_singleton.mp m
  have ea : ∀ j≤k, early j∈D := by
    intro j
    induction j with
    | zero => intro _; exact early_first h hh D sub hd mid
    | succ j ih =>
      intro hj
      have a:=ih (by omega)
      exact early_next h D sub hd mid j (by omega) (fun b=>by have e:=uniq j (by omega) a b; omega)
  have la' : ∀ d≤h-1-k,late (h-1-d)∈D := by
    intro d
    induction d with
    | zero => intro _; simpa using late_last h hh D sub hd mid
    | succ d ih =>
      intro bound
      have a:=ih (by omega)
      let j:=h-1-(d+1)
      have eq:j+1=h-1-d := by dsimp [j]; omega
      change late j∈D
      apply late_prev h D sub hd mid j (by dsimp [j]; omega)
      intro b
      rw [eq] at b
      have e:=uniq (h-1-d) (by omega) b a
      dsimp [j] at *
      omega
  have la : ∀ j<h,k≤j → late j∈D := by
    intro j hj kj
    have e:=la' (h-1-j) (by omega)
    simpa [show h-1-(h-1-j)=j by omega] using e
  refine ⟨k,hk,?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have m:=hp
    rw [middle_split h D sub mid] at m
    rcases Finset.mem_union.mp m with x|x
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp x
      obtain ⟨jh,a⟩:=(early_mem _ _ _).mp hj
      apply (pattern_early _ _ _).mpr
      by_contra no
      have e:=uniq j jh a (la j jh (by omega))
      omega
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp x
      obtain ⟨jh,b⟩:=(late_mem _ _ _).mp hj
      apply (pattern_late _ _ _).mpr
      refine ⟨jh,?_⟩
      by_contra no
      have e:=uniq j jh (ea j (by omega)) b
      omega
  · rw [pattern_card h k hk,card]

#print axioms pattern_card
#print axioms pattern_dom
#print axioms pattern_indep
#print axioms middle_pattern
end PerforatedGridProofKing

end
