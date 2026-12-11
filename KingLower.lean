module

public import StripGraph

@[expose] public section

namespace PerforatedGridProofKing
open PerforatedGridProofGeometry PerforatedGridProofStripGraph

def V (h : Nat) : Finset Cell := vertices 1 h

def close (a b : Int) : Prop := a≤b+1 ∧ b≤a+1
instance (a b : Int) : Decidable (close a b) := inferInstanceAs (Decidable (a≤b+1 ∧ b≤a+1))
def near (p q : Cell) : Prop := close p.1 q.1 ∧ close p.2 q.2
def dom (h : Nat) (D : Finset Cell) : Prop := ∀ p∈V h,∃ q∈D,near p q
def indep (D : Finset Cell) : Prop := ∀ p∈D,∀ q∈D,p≠q → ¬near p q

theorem V_mem (h : Nat) (x y : Int) :
    (x,y)∈V h ↔ 0≤x ∧ x<3 ∧ 0≤y ∧ y<3*(h:Int) ∧ ¬(x=1 ∧ y%3=1) := by
  rw [V,vertices_mem]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,by omega,c,d,?_⟩
    omega
  · rintro ⟨a,b,c,d,e⟩
    refine ⟨a,by omega,c,d,?_⟩
    omega

def side (D : Finset Cell) (s : Int) : Finset Cell :=
  D.filter (fun p=>close p.1 s)

theorem side_hit (h : Nat) (D : Finset Cell) (hd:dom h D) (s y : Int)
    (hs:s=0 ∨ s=2) (hy:0≤y ∧ y<3*(h:Int)) :
    ∃ q∈side D s,close q.2 y := by
  have hp:(s,y)∈V h := (V_mem h s y).mpr (by omega)
  obtain ⟨q,hq,hnear⟩:=hd (s,y) hp
  refine ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,?_⟩
  · have e:=hnear.1
    unfold close at e ⊢
    omega
  · have e:=hnear.2
    unfold close at e ⊢
    omega

/-- Witness rows with disjoint eligible centers force cardinality. -/
theorem witness_bound (S : Finset Cell) (n : Nat) (Y : Nat→Int)
    (hit : ∀ i<n,∃ p∈S,close p.2 (Y i))
    (sep : ∀ i<n,∀ j<n,∀ p∈S, close p.2 (Y i) → close p.2 (Y j) → i=j) :
    n≤S.card := by
  classical
  let f : Fin n→Cell := fun i=>Classical.choose (hit i.val i.isLt)
  have spec (i : Fin n) : f i∈S ∧ close (f i).2 (Y i.val) :=
    Classical.choose_spec (hit i.val i.isLt)
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have a:=spec i
    have b:=spec j
    rw [←e] at b
    exact sep i.val i.isLt j.val j.isLt (f i) a.1 a.2 b.2
  let T : Finset Cell := Finset.univ.image f
  have c:T.card=n := by simp [T,Finset.card_image_of_injective _ inj]
  have sub:T⊆S := by
    intro p hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
    exact (spec i).1
  exact c ▸ Finset.card_le_card sub

theorem side_lower (h : Nat) (D : Finset Cell) (hd:dom h D) (s : Int) (hs:s=0 ∨ s=2) :
    h≤(side D s).card := by
  apply witness_bound (side D s) h (fun i=>3*(i:Int))
  · intro i hi
    exact side_hit h D hd s _ hs (by omega)
  · intro i hi j hj p hp a b
    unfold close at a b
    omega

/-- Exactly h eligible centers must include a center at every row 3j+1.
    Shift witness rows after j; the only pair at distance two forces that center. -/
theorem side_tight_center (h : Nat) (D : Finset Cell) (hd:dom h D)
    (s : Int) (hs:s=0 ∨ s=2) (tight:(side D s).card=h)
    (j : Nat) (hj:j<h) :
    ∃ p∈side D s,p.2=3*(j:Int)+1 := by
  classical
  by_contra no
  let Y : Nat→Int := fun i=>3*(i:Int)-(if i≤j then 0 else 1)
  have big:h+1≤(side D s).card := by
    apply witness_bound (side D s) (h+1) Y
    · intro i hi
      apply side_hit h D hd s _ hs
      unfold Y
      split <;> omega
    · intro i hi k hk p hp a b
      have ne:p.2≠3*(j:Int)+1 := fun e=>no ⟨p,hp,e⟩
      unfold close at a b
      unfold Y at a b
      by_cases ij:i≤j <;> by_cases kj:k≤j <;> simp [ij,kj] at a b <;> omega
  omega

theorem side_tight_all (h : Nat) (D : Finset Cell) (hd:dom h D)
    (s : Int) (hs:s=0 ∨ s=2) (tight:(side D s).card=h) :
    ∀ p∈side D s, ∃ j<h,p.2=3*(j:Int)+1 := by
  classical
  let f : Fin h→Cell := fun i=>Classical.choose (side_tight_center h D hd s hs tight i.val i.isLt)
  have spec (i : Fin h) : f i∈side D s ∧ (f i).2=3*(i.val:Int)+1 :=
    Classical.choose_spec (side_tight_center h D hd s hs tight i.val i.isLt)
  have inj:Function.Injective f := by
    intro i j e
    have a:=(spec i).2
    have b:=(spec j).2
    rw [e] at a
    apply Fin.ext
    omega
  let T : Finset Cell := Finset.univ.image f
  have eq:T=side D s := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
      exact (spec i).1
    · rw [tight]
      simp [T,Finset.card_image_of_injective _ inj]
  intro p hp
  rw [←eq] at hp
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hp
  exact ⟨i.val,i.isLt,(spec i).2⟩

theorem side_tight_no_middle (h : Nat) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D)
    (s : Int) (hs:s=0 ∨ s=2) (tight:(side D s).card=h) :
    ∀ p∈side D s,p.1≠1 := by
  intro p hp e
  obtain ⟨j,hj,hy⟩:=side_tight_all h D hd s hs tight p hp
  have v:=(V_mem h p.1 p.2).mp (sub (Finset.mem_filter.mp hp).1)
  exact v.2.2.2.2 ⟨e,by omega⟩

theorem side_subset (D : Finset Cell) (s : Int) : side D s⊆D := Finset.filter_subset _ _

theorem king_lower (h : Nat) (hh:0<h) (D : Finset Cell) (sub:D⊆V h) (hd:dom h D) :
    h+1≤D.card := by
  have l:=side_lower h D hd 0 (Or.inl rfl)
  have r:=side_lower h D hd 2 (Or.inr rfl)
  have a:=Finset.card_le_card (side_subset D 0)
  have b:=Finset.card_le_card (side_subset D 2)
  by_contra no
  have eqD:D.card=h := by omega
  have el:side D 0=D := Finset.eq_of_subset_of_card_le (side_subset _ _) (by omega)
  have er:side D 2=D := Finset.eq_of_subset_of_card_le (side_subset _ _) (by omega)
  obtain ⟨p,hp⟩:=Finset.card_pos.mp (by omega : 0<D.card)
  have pl:p∈side D 0 := el.symm ▸ hp
  have pr:p∈side D 2 := er.symm ▸ hp
  have x: p.1=1 := by
    have al:=(Finset.mem_filter.mp pl).2
    have ar:=(Finset.mem_filter.mp pr).2
    unfold close at al ar
    omega
  exact side_tight_no_middle h D sub hd 0 (Or.inl rfl) (by omega) p pl x

#print axioms side_lower
#print axioms side_tight_all
#print axioms king_lower
end PerforatedGridProofKing

end
