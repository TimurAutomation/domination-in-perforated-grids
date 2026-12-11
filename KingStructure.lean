module

public import KingLower

@[expose] public section

namespace PerforatedGridProofKing
open PerforatedGridProofGeometry

def early (j : Nat) : Cell := (1,3*(j:Int))
def late (j : Nat) : Cell := (1,3*(j:Int)+2)

def earlyIdx (h : Nat) (D : Finset Cell) : Finset Nat :=
  (Finset.range h).filter (fun j=>early j∈D)

def lateIdx (h : Nat) (D : Finset Cell) : Finset Nat :=
  (Finset.range h).filter (fun j=>late j∈D)

theorem early_mem (h : Nat) (D : Finset Cell) (j : Nat) :
    j∈earlyIdx h D ↔ j<h ∧ early j∈D := by simp [earlyIdx]

theorem late_mem (h : Nat) (D : Finset Cell) (j : Nat) :
    j∈lateIdx h D ↔ j<h ∧ late j∈D := by simp [lateIdx]

theorem early_inj : Function.Injective early := by
  intro a b e
  have z:=congrArg Prod.snd e
  unfold early at z
  simp only [Prod.snd] at z
  omega

theorem late_inj : Function.Injective late := by
  intro a b e
  have z:=congrArg Prod.snd e
  unfold late at z
  simp only [Prod.snd] at z
  omega

theorem early_ne_late (a b : Nat) : early a≠late b := by
  intro e
  have z:=congrArg Prod.snd e
  unfold early late at z
  simp only [Prod.snd] at z
  omega

theorem middle_eligible (h : Nat) (D : Finset Cell) (sub:D⊆V h) (p : Cell)
    (hp:p∈D) (hx:p.1=1) (s : Int) (hs:s=0 ∨ s=2) : p∈side D s := by
  exact Finset.mem_filter.mpr ⟨hp,by unfold close; omega⟩

theorem minimum_middle (h : Nat) (hh:2≤h) (D : Finset Cell) (sub:D⊆V h)
    (hd:dom h D) (card:D.card=h+1) : ∀ p∈D,p.1=1 := by
  intro p hp
  have b:=(V_mem h p.1 p.2).mp (sub hp)
  by_contra ne
  have ex:p.1=0 ∨ p.1=2 := by omega
  have nomid : ∀ q∈D,q.1≠1 := by
    rcases ex with e|e
    · have no:p∉side D 2 := by
        intro m
        have a:=(Finset.mem_filter.mp m).2
        unfold close at a
        omega
      have strict:side D 2⊂D := Finset.ssubset_iff_subset_ne.mpr
        ⟨side_subset _ _,fun eq=>no (eq.symm ▸ hp)⟩
      have u:=Finset.card_lt_card strict
      have l:=side_lower h D hd 2 (Or.inr rfl)
      intro q hq eq
      exact side_tight_no_middle h D sub hd 2 (Or.inr rfl) (by omega)
        q (middle_eligible h D sub q hq eq 2 (Or.inr rfl)) eq
    · have no:p∉side D 0 := by
        intro m
        have a:=(Finset.mem_filter.mp m).2
        unfold close at a
        omega
      have strict:side D 0⊂D := Finset.ssubset_iff_subset_ne.mpr
        ⟨side_subset _ _,fun eq=>no (eq.symm ▸ hp)⟩
      have u:=Finset.card_lt_card strict
      have l:=side_lower h D hd 0 (Or.inl rfl)
      intro q hq eq
      exact side_tight_no_middle h D sub hd 0 (Or.inl rfl) (by omega)
        q (middle_eligible h D sub q hq eq 0 (Or.inl rfl)) eq
  have dis : Disjoint (side D 0) (side D 2) := by
    apply Finset.disjoint_left.mpr
    intro q l r
    obtain ⟨hq,a⟩:=Finset.mem_filter.mp l
    have b:=(Finset.mem_filter.mp r).2
    unfold close at a b
    exact nomid q hq (by omega)
  have U:side D 0 ∪ side D 2 ⊆ D :=
    Finset.union_subset (side_subset _ _) (side_subset _ _)
  have u:=Finset.card_le_card U
  rw [Finset.card_union_of_disjoint dis] at u
  have l:=side_lower h D hd 0 (Or.inl rfl)
  have r:=side_lower h D hd 2 (Or.inr rfl)
  omega

theorem middle_split (h : Nat) (D : Finset Cell) (sub:D⊆V h) (mid:∀ p∈D,p.1=1) :
    D=(earlyIdx h D).image early ∪ (lateIdx h D).image late := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,b,c,d,e⟩:=(V_mem h p.1 p.2).mp (sub hp)
    have x:=mid p hp
    let j:Nat := (p.2/3).toNat
    have jc:(j:Int)=p.2/3 := by dsimp [j]; omega
    have hj:j<h := by omega
    have mod:p.2%3=0 ∨ p.2%3=2 := by omega
    rcases mod with z|z
    · have eq:early j=p := by apply Prod.ext <;> simp [early] <;> omega
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,(early_mem _ _ _).mpr ⟨hj,eq.symm ▸ hp⟩,eq⟩)
    · have eq:late j=p := by apply Prod.ext <;> simp [late] <;> omega
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,(late_mem _ _ _).mpr ⟨hj,eq.symm ▸ hp⟩,eq⟩)
  · intro hp
    rcases Finset.mem_union.mp hp with a|b
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp a
      exact ((early_mem _ _ _).mp hj).2
    · obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp b
      exact ((late_mem _ _ _).mp hj).2

theorem middle_card (h : Nat) (D : Finset Cell) (sub:D⊆V h) (mid:∀ p∈D,p.1=1) :
    D.card=(earlyIdx h D).card+(lateIdx h D).card := by
  have d:Disjoint ((earlyIdx h D).image early) ((lateIdx h D).image late) := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨b,hb,e⟩:=Finset.mem_image.mp hb
    exact early_ne_late a b e.symm
  calc
    D.card = ((earlyIdx h D).image early ∪ (lateIdx h D).image late).card := congrArg Finset.card (middle_split h D sub mid)
    _ = _ := by rw [Finset.card_union_of_disjoint d,Finset.card_image_of_injective _ early_inj,Finset.card_image_of_injective _ late_inj]

theorem middle_each (h : Nat) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (mid:∀ p∈D,p.1=1) (j : Nat) (hj:j<h) : early j∈D ∨ late j∈D := by
  have p:(0,3*(j:Int)+1)∈V h := (V_mem _ _ _).mpr (by omega)
  obtain ⟨q,hq,n⟩:=hd _ p
  have x:=mid q hq
  have v:=(V_mem h q.1 q.2).mp (sub hq)
  have a:=n.2
  unfold close at a
  dsimp at a
  have eq:q=early j ∨ q=late j := by
    simp only [early,late,Prod.ext_iff]
    omega
  rcases eq with e|e
  · exact Or.inl (e ▸ hq)
  · exact Or.inr (e ▸ hq)

theorem idx_union (h : Nat) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (mid:∀ p∈D,p.1=1) :
    earlyIdx h D ∪ lateIdx h D=Finset.range h := by
  ext j
  rw [Finset.mem_union,early_mem,late_mem,Finset.mem_range]
  constructor
  · tauto
  · intro hj
    rcases middle_each h D sub hd mid j hj with a|b
    · exact Or.inl ⟨hj,a⟩
    · exact Or.inr ⟨hj,b⟩

theorem one_double (h : Nat) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (mid:∀ p∈D,p.1=1) (card:D.card=h+1) :
    ∃ k<h, earlyIdx h D ∩ lateIdx h D={k} := by
  have u:=idx_union h D sub hd mid
  have c:=middle_card h D sub mid
  have t:=Finset.card_union_add_card_inter (earlyIdx h D) (lateIdx h D)
  rw [u,Finset.card_range] at t
  have e:(earlyIdx h D ∩ lateIdx h D).card=1 := by omega
  obtain ⟨k,eq⟩:=Finset.card_eq_one.mp e
  have m:k∈earlyIdx h D ∩ lateIdx h D := by rw [eq]; simp
  exact ⟨k,((early_mem _ _ _).mp (Finset.mem_inter.mp m).1).1,eq⟩

#print axioms minimum_middle
#print axioms middle_split
#print axioms one_double
end PerforatedGridProofKing

end
