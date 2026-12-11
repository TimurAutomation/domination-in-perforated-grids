module

public import MaskGlobal

@[expose] public section

namespace PerforatedGridProofResidual
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity PerforatedGridProofMaskClassifier

def GoodOrientation (H : Finset Cell) (w h : Nat) (fx sw : Bool) : Prop :=
    sources (oriented H w h fx sw)={(0,0)} ∧
    sinks (oriented H w h fx sw)={((newW sw w h:Int)-1,(newH sw w h:Int)-1)}

def GoodThreshold (H : Finset Cell) (w h : Nat) : Prop :=
    ∃ fx sw : Bool, GoodOrientation H w h fx sw ∧
      Threshold (oriented H w h fx sw) (newW sw w h) (newH sw w h)

/-- Only the successful orientation needs the two unique extrema.
    No premise on the remaining three orientations. -/
theorem good_threshold_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (th : GoodThreshold H w h) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+1≤D.card) ∧
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+1 := by
  refine ⟨fun D hs hd=>frame_lower H D w h F hs hd,?_⟩
  obtain ⟨fx,sw,⟨src,snk⟩,asp,stairs,k,hk,thr⟩:=th
  let H' := oriented H w h fx sw
  have F' : Frame H' (newW sw w h) (newH sw w h) := norm_frame H w h F fx false sw
  obtain ⟨hs,hd,hi,hc,_⟩:=threshold_construct H' _ _ F' src snk asp stairs k hk thr
  let X : Int := if sw then (h:Int) else (w:Int)
  let Y : Int := if sw then (w:Int) else (h:Int)
  let a := if sw then false else fx
  let b := if sw then fx else false
  let D := normSet (3*X) (3*Y) a b sw (coverAt H' k)
  have back : normSet X Y a b sw H'=H := inverseSet _ _ _ _ _
  refine ⟨D,?_,?_,norm_independent _ _ _ _ _ _ hi,?_⟩
  · have z:=norm_sub H' _ X Y a b sw hs
    rw [back] at z
    exact z
  · have z:=norm_dom H' _ X Y a b sw hd
    rw [back] at z
    exact z
  · simpa [D,H',oriented,norm_card] using hc

/-- If all four raw thresholds fail, any one good orientation suffices
    for the matching +2 upper bound. -/
theorem no_threshold_one_good_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (bad : ¬ AnyThreshold H w h) (good : ∃ fx sw : Bool, GoodOrientation H w h fx sw) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+2≤D.card) ∧
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+2 := by
  refine ⟨?_,?_⟩
  · intro D hs hd
    by_contra no
    exact bad (any_threshold_necessary H D w h F hs hd (by omega))
  · obtain ⟨fx,sw,src,snk⟩:=good
    let Q:=oriented H w h fx sw
    obtain ⟨D,hs,hd,hi,hc⟩:=arbitrary_upper Q
    have src' : sources Q={(0,0)} := src
    have snk' : sinks Q={((newW sw w h:Int)-1,(newH sw w h:Int)-1)} := snk
    rw [src',snk',Finset.card_singleton,Finset.card_singleton] at hc
    let X : Int := if sw then (h:Int) else (w:Int)
    let Y : Int := if sw then (w:Int) else (h:Int)
    let a := if sw then false else fx
    let b := if sw then fx else false
    let E := normSet (3*X) (3*Y) a b sw D
    have back : normSet X Y a b sw Q=H := inverseSet _ _ _ _ _
    refine ⟨E,?_,?_,norm_independent _ _ _ _ _ _ hi,?_⟩
    · have z:=norm_sub Q D X Y a b sw hs
      rw [back] at z
      exact z
    · have z:=norm_dom Q D X Y a b sw hd
      rw [back] at z
      exact z
    · have e : E.card=2*H.card+1+1 := by simpa [E,Q,oriented,norm_card] using hc
      omega

#print axioms good_threshold_exact
#print axioms no_threshold_one_good_exact
/-- Every tight framed cover has exhausted its two defects on the outer frame. -/
theorem tight_no_inner (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (small : D.card≤2*H.card+1) :
    NoInnerDefect H D w h := by
  obtain ⟨hA,hE⟩:=frame_small_budget H D w h F hs hd small
  obtain ⟨⟨tx,ty⟩,ht,hta⟩:=frame_selected H D w h F hs hd hE .top
  obtain ⟨⟨bx,byy⟩,hb,hba⟩:=frame_selected H D w h F hs hd hE .bottom
  have dt:=frameA_degree H w h F _ _ (hs ht) hta
  have db:=frameA_degree H w h F _ _ (hs hb) hba
  have hh:=F.tall
  have ty' : ty=0 ∨ ty=1 := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hta
    omega
  have by' : byy=3*(h:Int)-1 ∨ byy=3*(h:Int)-2 := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hba
    omega
  have ne : ((tx,ty):Cell)≠(bx,byy) := by simp [Prod.mk.injEq]; omega
  intro x y hp deg
  by_cases q : (x,y)=(tx,ty)
  · have e : x=tx ∧ y=ty := by simpa [Prod.mk.injEq] using q
    have out:=frameA_outer .top w h _ _ hta
    omega
  by_cases r : (x,y)=(bx,byy)
  · have e : x=bx ∧ y=byy := by simpa [Prod.mk.injEq] using r
    have out:=frameA_outer .bottom w h _ _ hba
    omega
  exact False.elim (mask_three_defects H D _ _ _ ht hb hp ne (Ne.symm q) (Ne.symm r) dt db deg hA)

/-- A coarse block exposed on north, west and east cannot occur in a
    tight framed cover; the two top corners would both be forced selected. -/
theorem leaf_north_excludes (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (x y : Int) (hx : 0<x) (hx' : x+1<(w:Int)) (hy : 0<y) (hy' : y+1<(h:Int))
    (hp : (x,y)∈H) (north : (x,y-1)∉H) (west : (x-1,y)∉H) (east : (x+1,y)∉H) :
    2*H.card+2≤D.card := by
  by_contra no
  have small : D.card≤2*H.card+1 := by omega
  have ban:=tight_no_inner H D w h F hs hd small
  have hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp=>port_count_one H D hd (frame_small_budget H D w h F hs hd small).2 p hp
  have n:=vEdge_missing_zero H D w h hs ban x (y-1) (by omega) (by omega) (by omega) (by omega) (Or.inl north)
  have l:=hEdge_missing_zero H D w h hs ban (x-1) y (by omega) (by omega) (by omega) (by omega) (Or.inl west)
  have r:=hEdge_missing_zero H D w h hs ban x y (by omega) (by omega) (by omega) (by omega) (Or.inr east)
  have eq:=(four_port_equations H D hs hu x y hp).1
  have dl:=fine_dom_count H D hd _ _ (coarse_corner H x y hp 0 0 (by decide) (by decide))
  have dr:=fine_dom_count H D hd _ _ (coarse_corner H x y hp 2 0 (by decide) (by decide))
  have zl:=absent_corner_zero H D hs (x-1) y 2 0 west (by decide) (by decide)
  have zr:=absent_corner_zero H D hs (x+1) y 0 0 east (by decide) (by decide)
  have znl:=absent_corner_zero H D hs x (y-1) 0 2 north (by decide) (by decide)
  have znr:=absent_corner_zero H D hs x (y-1) 2 2 north (by decide) (by decide)
  have e1 : 3*(x-1)+2=3*x-1 := by omega
  have e2 : 3*(x-1)+3=3*x := by omega
  have e3 : 3*(x+1)=3*x+3 := by omega
  have e4 : 3*(y-1)+2=3*y-1 := by omega
  have e5 : 3*(y-1)+3=3*y := by omega
  have e6 : 3*x+2-1=3*x+1 := by omega
  have e7 : 3*x+2+1=3*x+3 := by omega
  unfold hEdge at l r
  unfold vEdge at n
  simp only [add_zero,e1,e2,e3,e4,e5,e6,e7] at zl zr znl znr dl dr l r n
  unfold vEdge at eq
  simp only [e4,e5] at eq
  omega

#print axioms tight_no_inner
#print axioms leaf_north_excludes

end PerforatedGridProofResidual

end
