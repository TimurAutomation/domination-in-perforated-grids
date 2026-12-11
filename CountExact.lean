module

public import MaskGlobal

@[expose] public section

namespace PerforatedGridProofCountExact
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity PerforatedGridProofMaskClassifier

theorem actual_threshold_support (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D)
    (k : Nat) (hk : k≤w+h-2)
    (thr : ∀ j≤w+h-2, incoming D j=(if j≤k then 1 else 0) ∧
      outgoing D j=(if k≤j then 1 else 0)) :
    ∀ j≤w+h-2, (beforeHole H j → j≤k) ∧ (afterHole H j → k≤j) := by
  have R:=routing_frame_west H D w h F hs hd small west
  have asp:=aspect _ _ _ _ R
  have hw:=F.wide
  have hh:=F.tall
  have hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp=>port_count_one H D hd (frame_small_budget H D w h F hs hd small).2 p hp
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


theorem full_sources_sinks (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h) :
    sources H={(0,0)} ∧ sinks H={((w:Int)-1,(h:Int)-1)} := by
  have hw:=F.wide
  have hh:=F.tall
  constructor
  · ext p
    rcases p with ⟨a,b⟩
    simp only [sources_mem, full_mem H w h F full,Finset.mem_singleton,Prod.mk.injEq]
    omega
  · ext p
    rcases p with ⟨a,b⟩
    simp only [sinks_mem, full_mem H w h F full,Finset.mem_singleton,Prod.mk.injEq]
    omega

theorem full_stairs (H : Finset Cell) (w h : Nat) (full : Full H w h) :
    ∀ i : Nat, i<w → i<h → ((i:Int),(i:Int))∈H ∧
      (i+1<h → ((i:Int),(i:Int)+1)∈H) := by
  intro i hi hj
  exact ⟨full _ _ (by omega) (by omega) (by omega) (by omega),
    fun e=>full _ _ (by omega) (by omega) (by omega) (by omega)⟩

theorem full_support_interval (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (asp : h=w ∨ h=w+1) (k : Nat) (hk : k≤w+h-2) :
    (∀ j≤w+h-2, (beforeHole H j → j≤k) ∧ (afterHole H j → k≤j)) ↔
      (1≤k ∧ k<w+h-2) := by
  have hw:=F.wide
  have hh:=F.tall
  constructor
  · intro e
    have a : beforeHole H 1 := by
      unfold beforeHole
      simp only [show (1:Nat)%2=1 by decide,if_neg (by decide : (1:Nat)≠0)]
      rw [full_mem H w h F full]
      omega
    have low:=(e 1 (by omega)).1 a
    let j:=w+h-3
    have hi : j≤w+h-2 := by dsimp [j]; omega
    have hole : afterHole H j := by
      unfold afterHole
      split <;> dsimp only <;> rw [full_mem H w h F full] <;> dsimp [j] at * <;> omega
    exact ⟨low,by have b:=(e j hi).2 hole; dsimp [j] at b; omega⟩
  · intro e j hj
    constructor
    · intro miss
      unfold beforeHole at miss
      split at miss <;> dsimp only at miss <;> rw [full_mem H w h F full] at miss <;> omega
    · intro miss
      unfold afterHole at miss
      split at miss <;> dsimp only at miss <;> rw [full_mem H w h F full] at miss <;> omega

theorem mem_of_sel_one (D : Finset Cell) (x y : Int) (h : sel D x y=1) : (x,y)∈D := by
  by_contra hn
  have z:=sel_zero D x y hn
  omega

theorem normalized_cover_complete (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (hs : D⊆block H) (hd : dominatesMask H D) (hi : independent D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D) :
    ∃ k : Nat, 1≤k ∧ k<w+h-2 ∧ D=coverAt H k := by
  have R:=routing_frame_west H D w h F hs hd small west
  have asp : h=w ∨ h=w+1 := by have e:=aspect _ _ _ _ R; omega
  obtain ⟨k,hk,thr,_⟩:=path_ports_threshold H D w h F full hs hd small west
  have support:=actual_threshold_support H D w h F hs hd small west k hk thr
  have interval:=(full_support_interval H w h F full asp k hk).mp support
  have ex:=full_sources_sinks H w h F full
  have stairs:=full_stairs H w h full
  have pk:=path_all H w h F asp stairs k hk
  obtain ⟨es,ed,ei,ec,ew⟩:=threshold_construct H w h F ex.1 ex.2 asp stairs k hk support
  refine ⟨k,interval.1,interval.2,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  rintro ⟨x,y⟩ hp
  have pm:=(coverAt_mem H k pk x y).mp hp
  let a : Int := x/3
  let b : Int := y/3
  have bd:=F.bounded a b pm.1
  have hw:=F.wide
  have hh:=F.tall
  have ax : ((a.toNat:Nat):Int)=a := by omega
  have bx : ((b.toNat:Nat):Int)=b := by omega
  have ce:=full_corners_unique H D (coverAt H k) w h F full hs hd hi small west
    es ed ei (by omega) ew b.toNat (by omega) a.toNat (by omega)
  unfold cornersEq at ce
  rw [ax,bx] at ce
  have hc : patAt k a b (x%3) (y%3) := pm.2
  have xx : x=3*a+x%3 := by dsimp [a]; omega
  have yy : y=3*b+y%3 := by dsimp [b]; omega
  have port (j : Nat) (hj : j≤w+h-2) (incomingBit : Bool)
      (selected : if incomingBit then j≤k else k≤j) :
      (if incomingBit then incoming D j else outgoing D j)=1 := by
    cases incomingBit
    · have h := (thr j hj).2
      dsimp at selected ⊢
      simpa [selected] using h
    · have h := (thr j hj).1
      dsimp at selected ⊢
      simpa [selected] using h
  unfold patAt at hc
  rcases hc with cell|cell|cell|cell|cell|cell
  · have exx : x=3*a+2 := by omega
    have eyy : y=3*b := by omega
    apply mem_of_sel_one
    rw [exx,eyy,ce.2.1,←exx,←eyy]
    exact sel_of_mem _ _ _ hp
  · have exx : x=3*a := by omega
    have eyy : y=3*b+2 := by omega
    apply mem_of_sel_one
    rw [exx,eyy,ce.2.2.2,←exx,←eyy]
    exact sel_of_mem _ _ _ hp
  · let j := 2*a.toNat+0
    have jc : (j:Int)=2*a := by dsimp [j]; omega
    have jh : j≤w+h-2 := by omega
    have jp : j%2=0 := by dsimp [j]; omega
    have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
    have s := port j jh true (by dsimp; omega)
    simp only [if_true,incoming,jp,if_pos rfl,ja] at s
    have exx : x=3*a+0 := by omega
    have eyy : y=3*a+1 := by omega
    apply mem_of_sel_one
    rw [exx,eyy]
    simpa using s
  · let j := 2*a.toNat+0
    have jc : (j:Int)=2*a := by dsimp [j]; omega
    have jh : j≤w+h-2 := by omega
    have jp : j%2=0 := by dsimp [j]; omega
    have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
    have s := port j jh false (by dsimp; omega)
    simp only [if_false,outgoing,jp,if_pos rfl,ja] at s
    have exx : x=3*a+1 := by omega
    have eyy : y=3*a+2 := by omega
    apply mem_of_sel_one
    rw [exx,eyy]
    simpa using s
  · let j := 2*a.toNat+1
    have jc : (j:Int)=2*a+1 := by dsimp [j]; omega
    have jh : j≤w+h-2 := by omega
    have jp : j%2=1 := by dsimp [j]; omega
    have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
    have s := port j jh true (by dsimp; omega)
    simp only [if_true,incoming,jp,if_neg (by decide : (1:Nat)≠0),ja] at s
    have exx : x=3*a+1 := by omega
    have eyy : y=3*(a+1)+0 := by omega
    apply mem_of_sel_one
    rw [exx,eyy]
    simpa using s
  · let j := 2*a.toNat+1
    have jc : (j:Int)=2*a+1 := by dsimp [j]; omega
    have jh : j≤w+h-2 := by omega
    have jp : j%2=1 := by dsimp [j]; omega
    have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
    have s := port j jh false (by dsimp; omega)
    simp only [if_false,outgoing,jp,if_neg (by decide : (1:Nat)≠0),ja] at s
    have exx : x=3*a+2 := by omega
    have eyy : y=3*(a+1)+1 := by omega
    apply mem_of_sel_one
    rw [exx,eyy]
    simpa using s

#print axioms normalized_cover_complete
end PerforatedGridProofCountExact

end
