module

public import MaskExact

@[expose] public section

namespace PerforatedGridProofMaskClassifier
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity

def oriented (H : Finset Cell) (w h : Nat) (fx sw : Bool) : Finset Cell :=
  normSet (w:Int) (h:Int) fx false sw H

def AllExtrema (H : Finset Cell) (w h : Nat) : Prop :=
  ∀ fx sw : Bool,
    sources (oriented H w h fx sw)={(0,0)} ∧
    sinks (oriented H w h fx sw)={((newW sw w h:Int)-1,(newH sw w h:Int)-1)}

def AnyThreshold (H : Finset Cell) (w h : Nat) : Prop :=
  ∃ fx sw : Bool, Threshold (oriented H w h fx sw) (newW sw w h) (newH sw w h)

theorem inverseSet (X Y : Int) (fx sw : Bool) (H : Finset Cell) :
    normSet (if sw then Y else X) (if sw then X else Y)
      (if sw then false else fx) (if sw then fx else false) sw
      (normSet X Y fx false sw H)=H := by
  ext p
  rw [norm_mem,norm_mem]
  rcases p with ⟨x,y⟩
  cases fx <;> cases sw <;> simp [denorm]

theorem any_threshold_necessary (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) : AnyThreshold H w h := by
  have go (fx sw : Bool) (west : denorm (3*(w:Int)) (3*(h:Int)) fx false sw (0,1)∈D) :
      AnyThreshold H w h := by
    let H' := oriented H w h fx sw
    let D' := normSet (3*(w:Int)) (3*(h:Int)) fx false sw D
    have hs' : D'⊆block H' := norm_sub H D _ _ fx false sw hs
    have hd' : dominatesMask H' D' := norm_dom H D _ _ fx false sw hd
    have small' : D'.card≤2*H'.card+1 := by simpa [H',D',oriented,norm_card] using small
    have west' : ((0,1):Cell)∈D' := (norm_mem _ _ _ _ _ _ _).mpr west
    exact ⟨fx,sw,mask_threshold_necessary H' D' _ _ (norm_frame H w h F fx false sw) hs' hd' small' west'⟩
  rcases top_corner_defect H D w h F hs hd small with e|e|e|e
  · exact go false false (by simpa [denorm] using e)
  · exact go false true (by simpa [denorm] using e)
  · exact go true false (by simpa [denorm] using e)
  · apply go true true
    have eq : denorm (3*(w:Int)) (3*(h:Int)) true false true (0,1)=(3*(w:Int)-2,0) := by
      simp [denorm,Prod.mk.injEq]; omega
    rwa [eq]

theorem any_threshold_construct (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (ext : AllExtrema H w h) (th : AnyThreshold H w h) :
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+1 := by
  obtain ⟨fx,sw,asp,stairs,k,hk,thr⟩:=th
  let H' := oriented H w h fx sw
  have F' : Frame H' (newW sw w h) (newH sw w h) := norm_frame H w h F fx false sw
  obtain ⟨src,snk⟩:=ext fx sw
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

open Classical in
theorem all_extrema_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (ext : AllExtrema H w h) :
    let n := 2*H.card+(if AnyThreshold H w h then 1 else 2)
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → n≤D.card) ∧
      ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=n := by
  classical
  dsimp
  by_cases th : AnyThreshold H w h
  · simp only [if_pos th]
    exact ⟨fun D hs hd=>frame_lower H D w h F hs hd,any_threshold_construct H w h F ext th⟩
  · simp only [if_neg th]
    constructor
    · intro D hs hd
      by_contra bad
      exact th (any_threshold_necessary H D w h F hs hd (by omega))
    · obtain ⟨D,hs,hd,hi,hc⟩:=arbitrary_upper H
      have ee:=ext false false
      have hn : oriented H w h false false=H := by
        ext p
        simp [oriented,norm_mem,denorm]
      rw [hn] at ee
      rw [ee.1,ee.2,Finset.card_singleton,Finset.card_singleton] at hc
      exact ⟨D,hs,hd,hi,by omega⟩

#print axioms all_extrema_exact

theorem oriented_swap_mem (H : Finset Cell) (w h : Nat) (fx : Bool) (x y : Int) :
    (x,y)∈oriented H w h fx true ↔ (y,x)∈oriented H w h fx false := by
  unfold oriented
  rw [norm_mem,norm_mem]
  cases fx <;> simp [denorm]

theorem swap_source_mem (H : Finset Cell) (w h : Nat) (fx : Bool) (x y : Int) :
    (x,y)∈sources (oriented H w h fx true) ↔ (y,x)∈sources (oriented H w h fx false) := by
  rw [sources_mem,sources_mem]
  simp only [oriented_swap_mem]
  tauto

theorem swap_sink_mem (H : Finset Cell) (w h : Nat) (fx : Bool) (x y : Int) :
    (x,y)∈sinks (oriented H w h fx true) ↔ (y,x)∈sinks (oriented H w h fx false) := by
  rw [sinks_mem,sinks_mem]
  simp only [oriented_swap_mem]
  tauto

theorem all_extrema_iff_two (H : Finset Cell) (w h : Nat) :
    AllExtrema H w h ↔ ∀ fx : Bool,
      sources (oriented H w h fx false)={(0,0)} ∧
      sinks (oriented H w h fx false)={((w:Int)-1,(h:Int)-1)} := by
  constructor
  · intro e fx
    simpa [newW,newH] using e fx false
  · intro e fx sw
    cases sw
    · simpa [newW,newH] using e fx
    · obtain ⟨s,t⟩:=e fx
      constructor
      · ext p
        rcases p with ⟨x,y⟩
        rw [swap_source_mem,s]
        simp [Prod.mk.injEq]
        tauto
      · ext p
        rcases p with ⟨x,y⟩
        rw [swap_sink_mem,t]
        simp [newW,newH,Prod.mk.injEq]
        tauto

theorem extrema_count_two (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (e : ∀ fx : Bool, (sources (oriented H w h fx false)).card=1 ∧
      (sinks (oriented H w h fx false)).card=1) : AllExtrema H w h := by
  apply (all_extrema_iff_two H w h).mpr
  intro fx
  let Q:=oriented H w h fx false
  have G : Frame Q w h := by
    simpa [Q,oriented,newW,newH] using norm_frame H w h F fx false false
  have hw:=G.wide
  have hh:=G.tall
  have s0 : (0,0)∈sources Q := by
    apply (sources_mem Q 0 0).mpr
    refine ⟨G.border 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl rfl),?_,?_⟩
    · intro z
      have b:=G.bounded _ _ z
      omega
    · intro z
      have b:=G.bounded _ _ z
      omega
  have t0 : ((w:Int)-1,(h:Int)-1)∈sinks Q := by
    apply (sinks_mem Q _ _).mpr
    refine ⟨G.border _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)),?_,?_⟩
    · intro z
      have b:=G.bounded _ _ z
      omega
    · intro z
      have b:=G.bounded _ _ z
      omega
  obtain ⟨sc,tc⟩:=e fx
  constructor
  · symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr s0)
    simpa [Q,sc]
  · symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr t0)
    simpa [Q,tc]

#print axioms extrema_count_two

end PerforatedGridProofMaskClassifier

end
