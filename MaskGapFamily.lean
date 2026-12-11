module

public import MaskComponents
public import MaskGapOrdinary

@[expose] public section

namespace PerforatedGridProofMaskComponents
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofMaskTransfer
def shiftCell (d : Int) (p : Cell) : Cell := (p.1+d,p.2)
def shiftSet (d : Int) (V : Finset Cell) : Finset Cell := V.image (shiftCell d)

theorem shift_inj (d : Int) : Function.Injective (shiftCell d) := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp only [shiftCell,Prod.mk.injEq] at h ⊢
  omega

theorem shift_hit (d : Int) (p q : Cell) : hit (shiftCell d p) (shiftCell d q) ↔ hit p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  simp only [shiftCell,hit,adjacent,Prod.mk.injEq]
  omega

theorem shift_mem (d : Int) (V : Finset Cell) (x y : Int) :
    (x,y)∈shiftSet d V ↔ (x-d,y)∈V := by
  unfold shiftSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,hm,h⟩
    simp only [shiftCell,Prod.mk.injEq] at h
    have e:(x-d,y)=(a,b) := by apply Prod.ext <;> simp <;> omega
    rwa [e]
  · intro hm
    exact ⟨(x-d,y),hm,by simp [shiftCell]⟩

theorem shift_card (d : Int) (V : Finset Cell) : (shiftSet d V).card=V.card :=
  Finset.card_image_of_injective _ (shift_inj d)

theorem shift_cancel (d : Int) (V : Finset Cell) : shiftSet d (shiftSet (-d) V)=V := by
  ext p
  rcases p with ⟨x,y⟩
  rw [shift_mem,shift_mem]
  simp

theorem shift_adj (d : Int) (p q : Cell) :
    adjacent (shiftCell d p) (shiftCell d q) ↔ adjacent p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  simp only [shiftCell,adjacent]
  omega

theorem shift_feasible (d : Int) (V D : Finset Cell) (ind : Bool) :
    feasible (shiftSet d V) (shiftSet d D) ind ↔ feasible V D ind := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,e⟩:=Finset.mem_image.mp (h.1 (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
      have z:=shift_inj d e
      rwa [←z]
    · intro p hp
      obtain ⟨q,hq,e⟩:=h.2.1 (shiftCell d p) (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
      exact ⟨r,hr,(shift_hit d p r).mp e⟩
    · intro hi p hp q hq a
      exact h.2.2 hi (shiftCell d p) (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
        (shiftCell d q) (Finset.mem_image.mpr ⟨q,hq,rfl⟩) ((shift_adj d p q).mpr a)
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨q,h.1 hq,rfl⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨r,hr,e⟩:=h.2.1 q hq
      exact ⟨shiftCell d r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,(shift_hit d q r).mpr e⟩
    · intro hi p hp q hq a
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hq
      exact h.2.2 hi r hr s hs ((shift_adj d r s).mp a)

theorem shift_minimum (d : Int) (V : Finset Cell) (ind : Bool) (k : Nat)
    (m:minimum V ind k) : minimum (shiftSet d V) ind k := by
  obtain ⟨⟨D,hd,hk⟩,lo⟩:=m
  refine ⟨⟨shiftSet d D,(shift_feasible d V D ind).mpr hd,by rw [shift_card,hk]⟩,?_⟩
  intro E he
  have h:feasible (shiftSet d V) (shiftSet d (shiftSet (-d) E)) ind := by
    rw [shift_cancel]
    exact he
  have z:=lo _ ((shift_feasible d V (shiftSet (-d) E) ind).mp h)
  simpa only [shift_card] using z

theorem block_shift (d : Int) (H : Finset Cell) :
    block (shiftSet d H)=shiftSet (3*d) (block H) := by
  ext p
  rcases p with ⟨x,y⟩
  rw [block_mem,shift_mem,shift_mem,block_mem]
  have e:(x-3*d)/3=x/3-d := by omega
  have r:(x-3*d)%3=x%3 := by omega
  rw [e,r]

def copies : Nat → Finset Cell
  | 0 => ∅
  | n+1 => copies n ∪ shiftSet (5*(n:Int)) PerforatedGridProofMaskGap.H

theorem copies_bounds (n : Nat) (p : Cell) (hp:p∈copies n) :
    0≤p.1 ∧ p.1+1<5*(n:Int) := by
  induction n with
  | zero => simp [copies] at hp
  | succ n ih =>
    rw [copies] at hp
    rcases Finset.mem_union.mp hp with h|h
    · have b:=ih h
      omega
    · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
      have b:=PerforatedGridProofMaskGap.bounds q.1 q.2 hq
      simp only [shiftCell]
      omega

-- This style linter exhausts heartbeats reducing the recursive mask; the kernel checks the full proof.
set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2000000 in
theorem copies_separated (n : Nat) :
    separated (block (copies n)) (block (shiftSet (5*(n:Int)) PerforatedGridProofMaskGap.H)) := by
  rintro ⟨x,y⟩ hx ⟨a,b⟩ ha hhit
  have cx: (x/3,y/3)∈copies n := ((block_mem (copies n) x y).mp hx).1
  have bx : x/3+1<5*(n:Int) := (copies_bounds n (x/3,y/3) cx).2
  have ca: (a/3,b/3)∈shiftSet (5*(n:Int)) PerforatedGridProofMaskGap.H :=
    ((block_mem (shiftSet (5*(n:Int)) PerforatedGridProofMaskGap.H) a b).mp ha).1
  have hq: (a/3-5*(n:Int),b/3)∈PerforatedGridProofMaskGap.H :=
    (shift_mem (5*(n:Int)) PerforatedGridProofMaskGap.H (a/3) (b/3)).mp ca
  have ba : 0≤a/3-5*(n:Int) := (PerforatedGridProofMaskGap.bounds _ _ hq).1
  clear hx ha cx ca hq
  have sepX : x+1<a := by omega
  simp only [PerforatedGridProofGeometry.hit,adjacent,Prod.mk.injEq] at hhit
  omega

theorem empty_minimum (ind : Bool) : minimum ∅ ind 0 := by
  refine ⟨⟨∅,?_,by simp⟩,fun D h=>Nat.zero_le _⟩
  simp [feasible,independent]

theorem copies_minimum (ind : Bool) (k : Nat) (m:minimum (block PerforatedGridProofMaskGap.H) ind k) (n : Nat) :
    minimum (block (copies n)) ind (n*k) := by
  induction n with
  | zero =>
    have e : block (copies 0)=∅ := by
      ext p
      rcases p with ⟨x,y⟩
      simp [copies,block_mem]
    rw [e,Nat.zero_mul]
    exact empty_minimum ind
  | succ n ih =>
    rw [copies,block_union,Nat.succ_mul]
    apply minimum_union _ _ _ _ _ (copies_separated n) ih
    rw [block_shift]
    exact shift_minimum _ _ _ _ m

theorem base_minimum (ind : Bool) : ∃ k : Nat,minimum (block PerforatedGridProofMaskGap.H) ind k := by
  obtain ⟨k,n,cert,⟨D,hs,hd,hi,hk⟩,lo,cnt⟩:=
    maskExact PerforatedGridProofMaskGap.H 3 4 (by decide) PerforatedGridProofMaskGap.bounds ind
  refine ⟨D.card,⟨⟨D,⟨hs,hd,hi⟩,rfl⟩,?_⟩⟩
  intro E he
  have z:=lo E he.1 he.2.1 he.2.2
  omega

/-- The gap is not merely nonzero: no universal constant bounds it on all
    finite coarse masks. The masks are explicit separated copies. -/
theorem gap_unbounded (n : Nat) :
    ∃ g i : Nat,minimum (block (copies n)) false g ∧
      minimum (block (copies n)) true i ∧ g+n≤i := by
  obtain ⟨g,mg⟩:=base_minimum false
  obtain ⟨i,mi⟩:=base_minimum true
  obtain ⟨⟨D,hs,hd,hk⟩,low⟩:=PerforatedGridProofMaskGap.strictGap
  have gle:=mg.2 D ⟨hs,hd,by intro h; cases h⟩
  obtain ⟨E,he,ec⟩:=mi.1
  have ile:=low E he.1 he.2.1 (he.2.2 rfl)
  have gap:g+1≤i := by omega
  refine ⟨n*g,n*i,copies_minimum false g mg n,copies_minimum true i mi n,?_⟩
  simpa [Nat.mul_add] using Nat.mul_le_mul_left n gap

theorem base_ordinary_exact : minimum (block PerforatedGridProofMaskGap.H) false 19 := by
  obtain ⟨⟨D,hs,hd,hk⟩,lo,_⟩:=PerforatedGridProofMaskGapOrdinary.exactOrdinary
  refine ⟨⟨D,⟨hs,hd,by intro h; cases h⟩,hk⟩,?_⟩
  intro E he
  exact lo E he.1 he.2.1

theorem base_independent_exact : minimum (block PerforatedGridProofMaskGap.H) true 20 := by
  obtain ⟨k,n,cert,⟨D,hs,hd,hi,hk⟩,lo,cnt⟩:=
    maskExact PerforatedGridProofMaskGap.H 3 4 (by decide) PerforatedGridProofMaskGap.bounds true
  change PerforatedGridProofMaskGap.board.fastEval true=some (k,n) at cert
  have eq:(k,n)=(20,3834) := Option.some.inj (cert.symm.trans PerforatedGridProofMaskGap.indValue)
  have hk':k=20 := congrArg Prod.fst eq
  refine ⟨⟨D,⟨hs,hd,hi⟩,by omega⟩,?_⟩
  intro E he
  have z:=lo E he.1 he.2.1 he.2.2
  omega

theorem exact_family (n : Nat) :
    minimum (block (copies n)) false (19*n) ∧ minimum (block (copies n)) true (20*n) := by
  constructor
  · simpa only [Nat.mul_comm] using copies_minimum false 19 base_ordinary_exact n
  · simpa only [Nat.mul_comm] using copies_minimum true 20 base_independent_exact n

#print axioms exact_family
#print axioms shift_minimum
#print axioms block_shift
#print axioms copies_minimum
#print axioms gap_unbounded

end PerforatedGridProofMaskComponents

end
