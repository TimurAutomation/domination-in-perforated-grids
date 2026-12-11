module

public import CountRigidity

@[expose] public section

namespace PerforatedGridProofMaskClassifier
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity

theorem normalized_no_inner_defect (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D) :
    NoInnerDefect H D w h := by
  obtain ⟨hA,hE⟩:=frame_small_budget H D w h F hs hd small
  have hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp => port_count_one H D hd hE p hp
  have hw:=F.wide
  have hh:=F.tall
  obtain ⟨⟨bx,byy⟩,hb,hba⟩:=frame_selected H D w h F hs hd hE .bottom
  have db:=frameA_degree H w h F _ _ (hs hb) hba
  have dw:=frame_outer_degree H w h F 0 1 (hs west) (by omega)
  have hby : byy=3*(h:Int)-1 ∨ byy=3*(h:Int)-2 := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hba
    omega
  have hwb : ((0,1):Cell)≠(bx,byy) := by
    simp [Prod.mk.injEq]
    omega
  have noThird : ∀ q∈D, (maskPortNeighbors H q).card=1 → q=(0,1) ∨ q=(bx,byy) := by
    intro q hq dq
    by_cases hq1 : q=(0,1)
    · exact Or.inl hq1
    by_cases hq2 : q=(bx,byy)
    · exact Or.inr hq2
    exact False.elim (mask_three_defects H D (0,1) (bx,byy) q west hb hq hwb
      (Ne.symm hq1) (Ne.symm hq2) dw db dq hA)
  obtain ⟨⟨rx,ry⟩,hr,hra⟩:=frame_selected H D w h F hs hd hE .right
  have dr:=frameA_degree H w h F _ _ (hs hr) hra
  have rb : ((rx,ry):Cell)=(bx,byy) := by
    rcases noThird _ hr dr with e|e
    · have hrx : rx=0 ∧ ry=1 := by simpa [Prod.mk.injEq] using e
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hra
      omega
    · exact e
  have hbr : frameA .right w h (bx,byy) := by simpa only [rb] using hra
  have bcoord : (bx=3*(w:Int)-1 ∧ byy=3*(h:Int)-2) ∨
      (bx=3*(w:Int)-2 ∧ byy=3*(h:Int)-1) := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hba hbr
    omega
  intro x y hp deg
  rcases noThird _ hp deg with e|e
  · have c : x=0 ∧ y=1 := by simpa [Prod.mk.injEq] using e
    omega
  · have c : x=bx ∧ y=byy := by simpa [Prod.mk.injEq] using e
    omega

theorem path_blocks (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D)
    (i : Nat) (hw : i<w) (hh : i<h) :
    ((i:Int),(i:Int))∈H ∧ (i+1<h → ((i:Int),(i:Int)+1)∈H) := by
  have R:=routing_frame_west H D w h F hs hd small west
  have ban:=normalized_no_inner_defect H D w h F hs hd small west
  have r:=route_prefix _ _ _ _ R i (by omega) (by omega)
  constructor
  · by_cases iz : i=0
    · subst i
      exact F.border 0 0 (by omega) (by have hw:=F.wide; omega) (by omega) (by have hh:=F.tall; omega) (Or.inl rfl)
    · by_contra no
      have z:=hEdge_missing_zero H D w h hs ban ((i:Int)-1) (i:Int)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by
          have e : (i:Int)-1+1=(i:Int) := by omega
          simpa only [e] using no))
      have e:=r.1.1
      omega
  · intro hn
    by_contra no
    have z:=vEdge_missing_zero H D w h hs ban (i:Int) (i:Int)
      (by omega) (by omega) (by omega) (by omega) (Or.inr no)
    have e:=r.1.2.2.2
    omega

theorem mask_path_ports_threshold (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D) :
    ∃ k≤w+h-2, (∀ j≤w+h-2, incoming D j=(if j≤k then 1 else 0) ∧
      outgoing D j=(if k≤j then 1 else 0)) ∧
      (∀ j≤w+h-2, (incoming D j=1 ∧ outgoing D j=1) ↔ j=k) := by
  have R:=routing_frame_west H D w h F hs hd small west
  have asp:=aspect _ _ _ _ R
  have hw:=F.wide
  have hh:=F.tall
  have hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp=>port_count_one H D hd (frame_small_budget H D w h F hs hd small).2 p hp
  apply staircase_threshold
  · intro j hj
    unfold incoming
    split <;> apply sel_le_one
  · intro j hj
    unfold outgoing
    split <;> apply sel_le_one
  · change sel D 0 1=1
    exact sel_of_mem _ _ _ west
  · let n:=w+h-2
    let i:=w-1
    have hi : i<w := by dsimp [i]; omega
    have hi' : i<h := by dsimp [i]; omega
    have r := route_prefix _ _ _ _ R i (by omega) (by omega)
    have outside : ∀ x y : Int, (3*(w:Int)≤x ∨ 3*(h:Int)≤y) → sel D x y=0 := by
      intro x y he
      apply sel_zero
      intro hm
      have b:=frame_bounds H w h F _ _ (hs hm)
      omega
    rcases asp with e|e
    · have j0 : n%2=0 := by dsimp [n]; omega
      have j1 : n/2=i := by dsimp [n,i]; omega
      change outgoing D n=1
      simp only [outgoing,j0,j1,if_true]
      have v:=r.1.2.2.2
      unfold vEdge at v
      have z:=outside (3*(i:Int)+1) (3*(i:Int)+3) (by dsimp [i]; omega)
      omega
    · have j0 : n%2≠0 := by dsimp [n]; omega
      have j1 : n/2=i := by dsimp [n,i]; omega
      change outgoing D n=1
      simp only [outgoing,j0,j1,if_false]
      have b:=r.2 (by dsimp [i]; omega)
      have v:=b.2.2.1
      unfold hEdge at v
      have z:=outside (3*(i:Int)+3) (3*((i:Int)+1)+1) (by dsimp [i]; omega)
      omega
  · intro j hj
    let i:=j/2
    have hi : i<w := by dsimp [i]; omega
    have hi' : i<h := by dsimp [i]; omega
    have r:=route_prefix _ _ _ _ R i (by omega) (by omega)
    by_cases even : j%2=0
    · have eo : (j+1)%2≠0 := by omega
      have ei : (j+1)/2=i := by dsimp [i]; omega
      change outgoing D j+incoming D (j+1)=1
      simp only [outgoing,incoming,even,eo,if_true,if_false,ei]
      have v:=r.1.2.2.2
      unfold vEdge at v
      have e : 3*((i:Int)+1)=3*(i:Int)+3 := by omega
      rw [e]
      exact v
    · have eo : (j+1)%2=0 := by omega
      have ei : (j+1)/2=i+1 := by dsimp [i]; omega
      have b:=r.2 (by dsimp [i]; omega)
      simp only [outgoing,incoming,even,eo,if_true,if_false,ei]
      have v:=b.2.2.1
      unfold hEdge at v
      have e : 3*((i+1:Nat):Int)=3*(i:Int)+3 := by omega
      rw [e]
      exact v
  · intro j hj
    let i:=j/2
    have hi : i<w := by dsimp [i]; omega
    have hi' : i<h := by dsimp [i]; omega
    have r:=route_prefix _ _ _ _ R i (by omega) (by omega)
    by_cases even : j%2=0
    · simp only [incoming,outgoing,even,if_true]
      exact local_A_ports H D hs hd hu (i:Int) (path_blocks H D w h F hs hd small west i hi hi').1 r.1
    · simp only [incoming,outgoing,even,if_false]
      exact local_B_ports H D hs hd hu (i:Int)
        ((path_blocks H D w h F hs hd small west i hi hi').2 (by dsimp [i]; omega)) (r.2 (by dsimp [i]; omega))

#print axioms normalized_no_inner_defect
#print axioms path_blocks
#print axioms mask_path_ports_threshold
/-- An absent support block forces selection of the adjacent path port.
    These four necessary conditions hold for ordinary, not only independent, domination. -/
theorem absent_corner_zero (H D : Finset Cell) (hs : D⊆block H)
    (x y a b : Int) (hole : (x,y)∉H)
    (ha : 0≤a ∧ a<3) (hb : 0≤b ∧ b<3) :
    sel D (3*x+a) (3*y+b)=0 := by
  apply sel_zero
  intro hm
  exact absent_block_cell H x y a b hole ha hb (hs hm)

theorem A_before (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (i : Int) (hp : (i,i)∈H)
    (r : stateA (hEdge D) (vEdge D) i) (hole : (i,i-1)∉H) :
    sel D (3*i) (3*i+1)=1 := by
  have a:=active_corners_zero H D hs hu i i
  have b:=active_corners_zero H D hs hu (i-1) i
  have z:=(a.1 r.1).1
  have zb:=(b.2.1 r.1).1
  have za:=absent_corner_zero H D hs i (i-1) 0 2 hole (by decide) (by decide)
  have n:=r.2.1
  unfold vEdge at n
  have dom:=fine_dom_count H D hd _ _ (coarse_corner H i i hp 0 0 (by decide) (by decide))
  have hb:=sel_le_one D (3*i) (3*i+1)
  have e1 : 3*(i-1)+2=3*i-1 := by omega
  have e2 : 3*(i-1)+3=3*i := by omega
  simp only [add_zero,e1,e2] at dom za zb n
  omega

theorem A_after (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (i : Int) (hp : (i,i)∈H)
    (r : stateA (hEdge D) (vEdge D) i) (hole : (i+1,i)∉H) :
    sel D (3*i+1) (3*i+2)=1 := by
  have a:=active_corners_zero H D hs hu i i
  have b:=active_corners_zero H D hs hu i (i+1)
  have z:=(a.2.2.2 r.2.2.2).2
  have e : i+1-1=i := by omega
  rw [e] at b
  have zb:=(b.2.2.1 r.2.2.2).2
  have za:=absent_corner_zero H D hs (i+1) i 0 2 hole (by decide) (by decide)
  have n:=r.2.2.1
  unfold hEdge at n
  have dom:=fine_dom_count H D hd _ _ (coarse_corner H i i hp 2 2 (by decide) (by decide))
  have hb:=sel_le_one D (3*i+1) (3*i+2)
  have e1 : 3*(i+1)=3*i+3 := by omega
  have e2 : 3*i+2-1=3*i+1 := by omega
  have e3 : 3*i+2+1=3*i+3 := by omega
  simp only [add_zero,e1,e2,e3] at dom za zb n
  omega

theorem B_before (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (i : Int) (hp : (i,i+1)∈H)
    (r : stateB (hEdge D) (vEdge D) i) (hole : (i-1,i+1)∉H) :
    sel D (3*i+1) (3*(i+1))=1 := by
  have a:=active_corners_zero H D hs hu i (i+1)
  have b:=active_corners_zero H D hs hu i i
  have e : i+1-1=i := by omega
  rw [e] at a
  have z:=(a.2.2.1 r.1).1
  have zb:=(b.2.2.2 r.1).1
  have za:=absent_corner_zero H D hs (i-1) (i+1) 2 0 hole (by decide) (by decide)
  have n:=r.2.1
  unfold hEdge at n
  have dom:=fine_dom_count H D hd _ _ (coarse_corner H i (i+1) hp 0 0 (by decide) (by decide))
  have hb:=sel_le_one D (3*i+1) (3*(i+1))
  have e1 : 3*(i-1)+2=3*i-1 := by omega
  have e2 : 3*(i-1)+3=3*i := by omega
  have e3 : 3*(i+1)-1=3*i+2 := by omega
  simp only [add_zero,e1,e2,e3] at dom za zb n
  omega

theorem B_after (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (i : Int) (hp : (i,i+1)∈H)
    (r : stateB (hEdge D) (vEdge D) i) (hole : (i,i+2)∉H) :
    sel D (3*i+2) (3*(i+1)+1)=1 := by
  have a:=active_corners_zero H D hs hu i (i+1)
  have b:=active_corners_zero H D hs hu (i+1) (i+1)
  have e : i+1-1=i := by omega
  rw [e] at b
  have z:=(a.2.1 r.2.2.1).2
  have zb:=(b.1 r.2.2.1).2
  have za:=absent_corner_zero H D hs i (i+2) 2 0 hole (by decide) (by decide)
  have n:=r.2.2.2
  unfold vEdge at n
  have dom:=fine_dom_count H D hd _ _ (coarse_corner H i (i+1) hp 2 2 (by decide) (by decide))
  have hb:=sel_le_one D (3*i+2) (3*(i+1)+1)
  have e1 : 3*(i+1)=3*i+3 := by omega
  have e2 : 3*i+2-1=3*i+1 := by omega
  have e3 : 3*i+2+1=3*i+3 := by omega
  have e4 : 3*(i+1)+2-1=3*i+4 := by omega
  have e5 : 3*(i+1)+2+1=3*i+6 := by omega
  have e6 : 3*(i+1)+1=3*i+4 := by omega
  have e7 : 3*(i+2)=3*i+6 := by omega
  have e8 : 3*i+3+2-1=3*i+4 := by omega
  have e9 : 3*i+3+2+1=3*i+6 := by omega
  have e10 : 3*i+3+1=3*i+4 := by omega
  simp only [add_zero,e1,e7] at z dom za zb n hb ⊢
  simp only [e2,e3,e8,e9,e10] at z dom za zb n hb ⊢
  omega

def beforeHole (H : Finset Cell) (j : Nat) : Prop :=
  let i : Int := (j/2:Nat)
  if j%2=0 then (i,i-1)∉H else (i-1,i+1)∉H
def afterHole (H : Finset Cell) (j : Nat) : Prop :=
  let i : Int := (j/2:Nat)
  if j%2=0 then (i+1,i)∉H else (i,i+2)∉H

/-- Exact necessity: a tight ordinary cover in normalized orientation gives
    a full staircase and a feasible threshold for the missing supports. -/
theorem mask_threshold_necessary (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D) :
    (h=w ∨ h=w+1) ∧
    (∀ i : Nat, i<w → i<h → ((i:Int),(i:Int))∈H ∧ (i+1<h → ((i:Int),(i:Int)+1)∈H)) ∧
    ∃ k≤w+h-2, ∀ j≤w+h-2, (beforeHole H j → j≤k) ∧ (afterHole H j → k≤j) := by
  have R:=routing_frame_west H D w h F hs hd small west
  have asp:=aspect _ _ _ _ R
  have hw:=F.wide
  have hh:=F.tall
  have hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp=>port_count_one H D hd (frame_small_budget H D w h F hs hd small).2 p hp
  have asn : h=w ∨ h=w+1 := by omega
  refine ⟨asn,fun i hi hj=>path_blocks H D w h F hs hd small west i hi hj,?_⟩
  obtain ⟨k,hk,thr,_⟩:=mask_path_ports_threshold H D w h F hs hd small west
  refine ⟨k,hk,?_⟩
  intro j hj
  let i:=j/2
  have hi : i<w := by dsimp [i]; omega
  have hi' : i<h := by dsimp [i]; omega
  have r:=route_prefix _ _ _ _ R i (by omega) (by omega)
  have e:=thr j hj
  have pp:=path_blocks H D w h F hs hd small west i hi hi'
  by_cases even : j%2=0
  · simp only [beforeHole,afterHole,incoming,outgoing,even,if_true] at e ⊢
    constructor
    · intro hole
      have q:=A_before H D hs hd hu (i:Int) pp.1 r.1 hole
      have qq : incoming D j=1 := by
        simpa only [incoming,even,if_true,if_false,i] using q
      have v:=(thr j hj).1
      by_contra no
      have nn : ¬ j≤k := by omega
      rw [qq,if_neg nn] at v
      omega
    · intro hole
      have q:=A_after H D hs hd hu (i:Int) pp.1 r.1 hole
      have qq : outgoing D j=1 := by
        simpa only [outgoing,even,if_true,if_false,i] using q
      have v:=(thr j hj).2
      by_contra no
      have nn : ¬ k≤j := by omega
      rw [qq,if_neg nn] at v
      omega
  · simp only [beforeHole,afterHole,incoming,outgoing,even,if_false] at e ⊢
    have i2 : i+1<h := by dsimp [i]; omega
    constructor
    · intro hole
      have q:=B_before H D hs hd hu (i:Int) (pp.2 i2) (r.2 (by omega)) hole
      have qq : incoming D j=1 := by
        simpa only [incoming,even,if_true,if_false,i] using q
      have v:=(thr j hj).1
      by_contra no
      have nn : ¬ j≤k := by omega
      rw [qq,if_neg nn] at v
      omega
    · intro hole
      have q:=B_after H D hs hd hu (i:Int) (pp.2 i2) (r.2 (by omega)) hole
      have qq : outgoing D j=1 := by
        simpa only [outgoing,even,if_true,if_false,i] using q
      have v:=(thr j hj).2
      by_contra no
      have nn : ¬ k≤j := by omega
      rw [qq,if_neg nn] at v
      omega

#print axioms mask_threshold_necessary

/-- The staircase cell at path index j (even A, odd B). -/
def pathCell (j : Nat) : Cell :=
  ((j/2:Nat),(j/2:Nat)+(j%2:Nat))

def secondAt (k : Nat) (p : Cell) : Cell :=
  if p.2=p.1 then
    if 2*p.1≤(k:Int) then (0,1) else (1,2)
  else if p.2=p.1+1 then
    if 2*p.1+1≤(k:Int) then (1,0) else (2,1)
  else (0,2)

def extraAt (k : Nat) : Cell :=
  let i : Int := (k/2:Nat)
  if k%2=0 then (3*i+1,3*i+2) else (3*i+2,3*(i+1)+1)

theorem secondAt_bounds (k : Nat) (p : Cell) :
    0≤(secondAt k p).1 ∧ (secondAt k p).1<3 ∧
    0≤(secondAt k p).2 ∧ (secondAt k p).2<3 := by
  unfold secondAt
  split
  · split <;> decide
  · split
    · split <;> decide
    · decide

theorem first_ne_secondAt (k : Nat) (p : Cell) : first p≠secondAt k p := by
  rcases p with ⟨a,b⟩
  by_cases e : b=a
  · have n : b≠a+1 := by omega
    simp [first,secondAt,e,n]
    split <;> decide
  · by_cases e' : b=a+1
    · simp [first,secondAt,e,e']
      split <;> decide
    · simp [first,secondAt,e,e']

theorem extra_quot (k : Nat) :
    ((extraAt k).1/3,(extraAt k).2/3)=pathCell k := by
  unfold extraAt pathCell
  by_cases e : k%2=0
  · simp only [e,if_true,Prod.mk.injEq]
    omega
  · simp only [e,if_false,Prod.mk.injEq]
    omega

theorem extra_res (k : Nat) :
    ((extraAt k).1%3,(extraAt k).2%3)=(if k%2=0 then (1,2) else (2,1)) := by
  unfold extraAt
  split <;> simp only [Prod.mk.injEq] <;> omega

theorem extra_res_ne_first (k : Nat) :
    ((extraAt k).1%3,(extraAt k).2%3)≠first (pathCell k) := by
  rw [extra_res]
  unfold pathCell first
  by_cases e : k%2=0
  · simp only [e,if_true]
    have n : ((k/2:Nat):Int)+0≠((k/2:Nat):Int)+1 := by omega
    simp [n]
  · have r : k%2=1 := by omega
    simp [e,r]

theorem extra_res_ne_second (k : Nat) :
    ((extraAt k).1%3,(extraAt k).2%3)≠secondAt k (pathCell k) := by
  rw [extra_res]
  unfold pathCell secondAt
  by_cases e : k%2=0
  · simp only [e,if_true]
    have he : 2*((k/2:Nat):Int)≤(k:Int) := by omega
    simp [he] <;> omega
  · have r : k%2=1 := by omega
    have he : 2*((k/2:Nat):Int)+1≤(k:Int) := by omega
    have ne : ((k/2:Nat):Int)+1≠((k/2:Nat):Int) := by omega
    simp [e,r,he,ne] <;> omega

def coverAt (H : Finset Cell) (k : Nat) : Finset Cell :=
  insert (extraAt k) (H.image (lift first) ∪ H.image (lift (secondAt k)))

theorem coverAt_card (H : Finset Cell) (k : Nat) : (coverAt H k).card=2*H.card+1 := by
  classical
  have dj : Disjoint (H.image (lift first)) (H.image (lift (secondAt k))) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ ha hb
    have ha' := (lift_mem H first first_bounds x y).mp ha
    have hb' := (lift_mem H (secondAt k) (secondAt_bounds k) x y).mp hb
    exact first_ne_secondAt k _ (ha'.2.symm.trans hb'.2)
  have ne : extraAt k∉H.image (lift first) ∪ H.image (lift (secondAt k)) := by
    intro hm
    rcases Finset.mem_union.mp hm with hm|hm
    · have he:=(lift_mem H first first_bounds (extraAt k).1 (extraAt k).2).mp hm
      rw [extra_quot] at he
      exact extra_res_ne_first k he.2
    · have he:=(lift_mem H (secondAt k) (secondAt_bounds k) (extraAt k).1 (extraAt k).2).mp hm
      rw [extra_quot] at he
      exact extra_res_ne_second k he.2
  rw [coverAt,Finset.card_insert_of_notMem ne,Finset.card_union_of_disjoint dj,
    Finset.card_image_of_injective _ (lift_inj first first_bounds),
    Finset.card_image_of_injective _ (lift_inj (secondAt k) (secondAt_bounds k))]
  omega

def patAt (k : Nat) (a b u v : Int) : Prop :=
  (u=2 ∧ v=0 ∧ b≠a+1) ∨
  (u=0 ∧ v=2 ∧ b≠a) ∨
  (u=0 ∧ v=1 ∧ b=a ∧ 2*a≤(k:Int)) ∨
  (u=1 ∧ v=2 ∧ b=a ∧ (k:Int)≤2*a) ∨
  (u=1 ∧ v=0 ∧ b=a+1 ∧ 2*a+1≤(k:Int)) ∨
  (u=2 ∧ v=1 ∧ b=a+1 ∧ (k:Int)≤2*a+1)

theorem extra_mem_iff (k : Nat) (x y : Int) :
    (x,y)=extraAt k ↔
    (x%3=1 ∧ y%3=2 ∧ y/3=x/3 ∧ (k:Int)=2*(x/3)) ∨
    (x%3=2 ∧ y%3=1 ∧ y/3=x/3+1 ∧ (k:Int)=2*(x/3)+1) := by
  unfold extraAt
  by_cases e : k%2=0
  · simp only [e,if_true,Prod.mk.injEq]
    omega
  · simp only [e,if_false,Prod.mk.injEq]
    omega

theorem coverAt_mem (H : Finset Cell) (k : Nat) (path : pathCell k∈H) (x y : Int) :
    (x,y)∈coverAt H k ↔ (x/3,y/3)∈H ∧ patAt k (x/3) (y/3) (x%3) (y%3) := by
  rw [coverAt,Finset.mem_insert,Finset.mem_union,lift_mem H first first_bounds,
    lift_mem H (secondAt k) (secondAt_bounds k)]
  have extra : (x,y)=extraAt k → (x/3,y/3)∈H := by
    intro e
    have q:=extra_quot k
    rw [←e] at q
    simpa only [q] using path
  rw [extra_mem_iff] at extra ⊢
  by_cases hm : (x/3,y/3)∈H
  · simp only [hm,true_and]
    unfold first secondAt patAt
    by_cases a : y/3=x/3
    · have b : y/3≠x/3+1 := by omega
      by_cases z : 2*(x/3)≤(k:Int) <;> simp [a,b,z] <;> omega
    · by_cases b : y/3=x/3+1
      · by_cases z : 2*(x/3)+1≤(k:Int) <;> simp [a,b,z] <;> omega
      · simp [a,b]
  · simp only [hm,false_and,or_false]
    tauto

theorem coverAt_subset (H : Finset Cell) (k : Nat) (path : pathCell k∈H) : coverAt H k⊆block H := by
  rintro ⟨x,y⟩ hp
  have e:=(coverAt_mem H k path x y).mp hp
  exact (block_mem H x y).mpr ⟨e.1,by unfold patAt at e; omega⟩

theorem coverAt_no_right (H : Finset Cell) (k : Nat) (path : pathCell k∈H) (x y : Int)
    (a : (x,y)∈coverAt H k) (b : (x+1,y)∈coverAt H k) : False := by
  have a:=(coverAt_mem H k path x y).mp a
  have b:=(coverAt_mem H k path (x+1) y).mp b
  unfold patAt at a b
  rcases a.2 with a|a|a|a|a|a <;> rcases b.2 with b|b|b|b|b|b <;> omega

theorem coverAt_no_down (H : Finset Cell) (k : Nat) (path : pathCell k∈H) (x y : Int)
    (a : (x,y)∈coverAt H k) (b : (x,y+1)∈coverAt H k) : False := by
  have a:=(coverAt_mem H k path x y).mp a
  have b:=(coverAt_mem H k path x (y+1)).mp b
  unfold patAt at a b
  rcases a.2 with a|a|a|a|a|a <;> rcases b.2 with b|b|b|b|b|b <;> omega

theorem coverAt_independent (H : Finset Cell) (k : Nat) (path : pathCell k∈H) : independent (coverAt H k) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq ha
  change (y=v ∧ (x+1=u ∨ u+1=x)) ∨ (x=u ∧ (y+1=v ∨ v+1=y)) at ha
  rcases ha with ⟨h,he|he⟩|⟨h,he|he⟩
  · subst v; subst u; exact coverAt_no_right H k path x y hp hq
  · subst v; subst x; exact coverAt_no_right H k path u y hq hp
  · subst u; subst v; exact coverAt_no_down H k path x y hp hq
  · subst u; subst y; exact coverAt_no_down H k path x v hq hp

#print axioms coverAt_card
#print axioms coverAt_independent

end PerforatedGridProofMaskClassifier

end
