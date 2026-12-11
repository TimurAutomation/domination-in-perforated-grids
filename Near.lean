module

public import Counting

@[expose] public section

namespace PerforatedGridProofNear
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting

-- One corner and one additional cell per block, and the single extra north port at B_0.
def first (p : Cell) : Cell :=
  if p.2=p.1+1 then (0,2) else (2,0)
def second (p : Cell) : Cell :=
  if p.2=p.1 then (if p.1=0 then (0,1) else (1,2))
  else if p.2=p.1+1 then (2,1) else (0,2)
def lift (f : Cell → Cell) (p : Cell) : Cell := refineCell (p,f p)

theorem first_bounds (p : Cell) : 0≤(first p).1 ∧ (first p).1<3 ∧
    0≤(first p).2 ∧ (first p).2<3 := by
  unfold first
  split <;> decide

theorem second_bounds (p : Cell) : 0≤(second p).1 ∧ (second p).1<3 ∧
    0≤(second p).2 ∧ (second p).2<3 := by
  unfold second
  split
  · split <;> decide
  · split <;> decide

theorem lift_quot (f : Cell → Cell) (hb : ∀ p, 0≤(f p).1 ∧ (f p).1<3 ∧
    0≤(f p).2 ∧ (f p).2<3) (p : Cell) :
    ((lift f p).1/3,(lift f p).2/3)=p := by
  rcases p with ⟨a,b⟩
  have h:=hb (a,b)
  simp only [lift,refineCell,Prod.mk.injEq]
  omega

theorem lift_res (f : Cell → Cell) (hb : ∀ p, 0≤(f p).1 ∧ (f p).1<3 ∧
    0≤(f p).2 ∧ (f p).2<3) (p : Cell) :
    ((lift f p).1%3,(lift f p).2%3)=f p := by
  have h:=hb p
  rcases p with ⟨a,b⟩
  rcases he : f (a,b) with ⟨u,v⟩
  rw [he] at h
  simp only [lift,refineCell,he,Prod.mk.injEq]
  omega

theorem lift_inj (f : Cell → Cell) (hb : ∀ p, 0≤(f p).1 ∧ (f p).1<3 ∧
    0≤(f p).2 ∧ (f p).2<3) :
    Function.Injective (lift f) := by
  intro a b h
  have ha:=lift_quot f hb a
  have hb' := lift_quot f hb b
  rw [h] at ha
  exact ha.symm.trans hb'

theorem lift_mem (H : Finset Cell) (f : Cell → Cell)
    (hb : ∀ p, 0≤(f p).1 ∧ (f p).1<3 ∧ 0≤(f p).2 ∧ (f p).2<3) (x y : Int) :
    (x,y)∈H.image (lift f) ↔ (x/3,y/3)∈H ∧ (x%3,y%3)=f (x/3,y/3) := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h
    have hq:=lift_quot f hb p
    have hr:=lift_res f hb p
    rw [he] at hq hr
    dsimp at hq hr
    exact ⟨hq.symm ▸ hp,hr.trans (congrArg f hq.symm)⟩
  · rintro ⟨hp,hr⟩
    refine Finset.mem_image.mpr ⟨(x/3,y/3),hp,?_⟩
    unfold lift refineCell
    rw [←hr]
    simp only [Prod.mk.injEq]
    omega

def witness (H : Finset Cell) : Finset Cell :=
  insert (1,3) (H.image (lift first) ∪ H.image (lift second))

theorem first_ne_second (p : Cell) : first p≠second p := by
  rcases p with ⟨a,b⟩
  by_cases e : b=a
  · have n : b≠a+1 := by omega
    simp [first,second,e,n]
    split <;> decide
  · by_cases e' : b=a+1
    · simp [first,second,e,e']
    · simp [first,second,e,e']

theorem witness_card (H : Finset Cell) : (witness H).card=2*H.card+1 := by
  classical
  have dj : Disjoint (H.image (lift first)) (H.image (lift second)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ ha hb
    have ha' := (lift_mem H first first_bounds x y).mp ha
    have hb' := (lift_mem H second second_bounds x y).mp hb
    exact first_ne_second _ (ha'.2.symm.trans hb'.2)
  have ne : ((1,3):Cell)∉H.image (lift first) ∪ H.image (lift second) := by
    intro hm
    rcases Finset.mem_union.mp hm with hm|hm
    · have hh:=(lift_mem H first first_bounds 1 3).mp hm
      have e : ((1:Int)/3,(3:Int)/3)=(0,1) := by decide
      rw [e] at hh
      have no : ((1:Int)%3,(3:Int)%3)≠first (0,1) := by decide
      exact no hh.2
    · have hh:=(lift_mem H second second_bounds 1 3).mp hm
      have e : ((1:Int)/3,(3:Int)/3)=(0,1) := by decide
      rw [e] at hh
      have no : ((1:Int)%3,(3:Int)%3)≠second (0,1) := by decide
      exact no hh.2
  rw [witness,Finset.card_insert_of_notMem ne,Finset.card_union_of_disjoint dj,
    Finset.card_image_of_injective _ (lift_inj first first_bounds),
    Finset.card_image_of_injective _ (lift_inj second second_bounds)]
  omega

-- Explicit arithmetic membership avoids any dependence on search or finite enumeration.
def pat (a b u v : Int) : Prop :=
  (u=2 ∧ v=0 ∧ b≠a+1) ∨
  (u=0 ∧ v=2 ∧ (b=a+1 ∨ (b≠a ∧ b≠a+1))) ∨
  (u=0 ∧ v=1 ∧ b=a ∧ a=0) ∨
  (u=1 ∧ v=2 ∧ b=a ∧ a≠0) ∨
  (u=2 ∧ v=1 ∧ b=a+1)

theorem witness_mem (H : Finset Cell) (x y : Int) :
    (x,y)∈witness H ↔ (x=1 ∧ y=3) ∨
      ((x/3,y/3)∈H ∧ pat (x/3) (y/3) (x%3) (y%3)) := by
  rw [witness,Finset.mem_insert,Finset.mem_union,lift_mem H first first_bounds,
    lift_mem H second second_bounds]
  simp only [Prod.mk.injEq]
  unfold first second pat
  by_cases a : y/3=x/3
  · have b : y/3≠x/3+1 := by omega
    by_cases z : x/3=0 <;> simp [a,b,z] <;> tauto
  · by_cases b : y/3=x/3+1 <;> simp [a,b] <;> tauto

theorem full_mem (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h) (a b : Int) :
    (a,b)∈H ↔ 0≤a ∧ a<(w:Int) ∧ 0≤b ∧ b<(h:Int) := by
  constructor
  · exact F.bounded a b
  · rintro ⟨a1,a2,b1,b2⟩
    exact full a b a1 a2 b1 b2

theorem witness_subset (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h) :
    witness H⊆block H := by
  rintro ⟨x,y⟩ hp
  rcases (witness_mem H x y).mp hp with he|⟨hm,hr⟩
  · obtain ⟨rfl,rfl⟩:=he
    apply (block_mem H 1 3).mpr
    have h0 : (0,1)∈H := full 0 1 (by omega) (by have hw:=F.wide; omega) (by omega) (by have hh:=F.tall; omega)
    exact ⟨h0,by decide⟩
  · exact (block_mem H x y).mpr ⟨hm,by unfold pat at hr; omega⟩

theorem witness_no_right (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h) (x y : Int)
    (a : (x,y)∈witness H) (b : (x+1,y)∈witness H) : False := by
  have a := (witness_mem H x y).mp a
  have b := (witness_mem H (x+1) y).mp b
  simp only [full_mem H w h F full,pat] at a b
  omega

theorem witness_no_down (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h) (x y : Int)
    (a : (x,y)∈witness H) (b : (x,y+1)∈witness H) : False := by
  have a := (witness_mem H x y).mp a
  have b := (witness_mem H x (y+1)).mp b
  simp only [full_mem H w h F full,pat] at a b
  omega

theorem witness_independent (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h) : independent (witness H) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq ha
  change (y=v ∧ (x+1=u ∨ u+1=x)) ∨ (x=u ∧ (y+1=v ∨ v+1=y)) at ha
  rcases ha with ⟨h,he|he⟩|⟨h,he|he⟩
  · subst v; subst u; exact witness_no_right H w h F full x y hp hq
  · subst v; subst x; exact witness_no_right H w h F full u y hq hp
  · subst u; subst v; exact witness_no_down H w h F full x y hp hq
  · subst u; subst y; exact witness_no_down H w h F full x v hq hp

set_option maxHeartbeats 2000000 in
theorem witness_dominates (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h)
    (aspect : h=w ∨ h=w+1) : dominatesMask H (witness H) := by
  rintro ⟨x,y⟩ hp
  have hm:=(block_mem H x y).mp hp
  rw [full_mem H w h F full] at hm
  have hw:=F.wide
  have hh:=F.tall
  have eq : (h:Int)=(w:Int) ∨ (h:Int)=(w:Int)+1 := by omega
  have cases : (x%3=0 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=2) ∨
    (x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=0) ∨
    (x%3=0 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=2) ∨
    (x%3=2 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=0) := by omega
  by_cases a : y/3=x/3
  · by_cases z : x/3=0
    · rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
      · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          right
          left
          omega
      · refine ⟨(x+1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          left
          omega
      · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          right
          left
          omega
      · refine ⟨(x,y),?_,Or.inl rfl⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
      · refine ⟨(x,y),?_,Or.inl rfl⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          right
          left
          omega
      · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        left
        omega
      · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
      · refine ⟨(x+1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
    · rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
      · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          left
          omega
      · refine ⟨(x-1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          right
          right
          left
          omega
      · refine ⟨(x+1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          right
          right
          left
          omega
      · refine ⟨(x,y),?_,Or.inl rfl⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
      · refine ⟨(x-1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          right
          right
          right
          omega
      · refine ⟨(x,y),?_,Or.inl rfl⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          right
          right
          left
          omega
      · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
      · refine ⟨(x+1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
  · by_cases b : y/3=x/3+1
    · by_cases z : x/3=0
      · rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
        · refine ⟨(x+1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          left
          omega
        · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            right
            right
            right
            omega
        · refine ⟨(x,y),?_,Or.inl rfl⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
        · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            right
            right
            right
            omega
        · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
        · refine ⟨(x-1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
        · refine ⟨(x,y),?_,Or.inl rfl⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            right
            right
            right
            omega
        · refine ⟨(x,y),?_,Or.inl rfl⟩
          apply (witness_mem H _ _).mpr
          left
          omega
      · rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
        · refine ⟨(x-1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            left
            omega
        · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            right
            right
            right
            omega
        · refine ⟨(x,y),?_,Or.inl rfl⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
        · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            right
            right
            right
            omega
        · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
        · refine ⟨(x-1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
        · refine ⟨(x,y),?_,Or.inl rfl⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            right
            right
            right
            omega
        · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            right
            right
            left
            omega
    · rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
      · by_cases edge : 0<x/3
        · refine ⟨(x-1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            left
            omega
        · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
      · by_cases edge : x/3+1<(w:Int)
        · refine ⟨(x+1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            right
            left
            omega
        · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
          apply (witness_mem H _ _).mpr
          right
          constructor
          · exact (full_mem H w h F full _ _).mpr (by omega)
          · unfold pat
            left
            omega
      · refine ⟨(x,y),?_,Or.inl rfl⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          left
          omega
      · refine ⟨(x,y),?_,Or.inl rfl⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
      · refine ⟨(x,y+1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          left
          omega
      · refine ⟨(x-1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          right
          left
          omega
      · refine ⟨(x,y-1),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega
      · refine ⟨(x+1,y),?_,Or.inr (by simp [adjacent] <;> omega)⟩
        apply (witness_mem H _ _).mpr
        right
        constructor
        · exact (full_mem H w h F full _ _).mpr (by omega)
        · unfold pat
          left
          omega

theorem full_near_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (aspect : h=w ∨ h=w+1) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+1≤D.card) ∧
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+1 := by
  exact ⟨fun D hs hd => frame_lower H D w h F hs hd,
    witness H,witness_subset H w h F full,witness_dominates H w h F full aspect,
    witness_independent H w h F full,witness_card H⟩

#print axioms full_near_exact
theorem swap_twice (X Y : Int) (H : Finset Cell) :
    normSet Y X false false true (normSet X Y false false true H)=H := by
  ext p
  rw [norm_mem,norm_mem]
  rcases p with ⟨x,y⟩
  simp [denorm]

theorem full_rectangle_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) :
    let k := 2*H.card+(if w≤h+1 ∧ h≤w+1 then 1 else 2)
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → k≤D.card) ∧
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=k := by
  dsimp
  split
  · rename_i close
    by_cases hh : h=w ∨ h=w+1
    · exact full_near_exact H w h F full hh
    · have hw : w=h+1 := by omega
      let Q := normSet (w:Int) (h:Int) false false true H
      have F' : Frame Q h w := norm_frame H w h F false false true
      have full' : Full Q h w := full_norm H w h full false false true
      obtain ⟨D,hs,hd,hi,hc⟩ := (full_near_exact Q h w F' full' (Or.inr hw)).2
      let E := normSet (3*(h:Int)) (3*(w:Int)) false false true D
      refine ⟨fun D hs hd => frame_lower H D w h F hs hd,E,?_,?_,norm_independent D _ _ _ _ _ hi,?_⟩
      · have e := norm_sub Q D (h:Int) (w:Int) false false true hs
        simpa [Q,E,swap_twice] using e
      · have e := norm_dom Q D (h:Int) (w:Int) false false true hd
        simpa [Q,E,swap_twice] using e
      · simpa [Q,E,norm_card] using hc
  · rename_i far
    exact full_elongated_exact H w h F full (by omega)

#print axioms full_rectangle_exact

end PerforatedGridProofNear

end
