module

public import CountCard

@[expose] public section

namespace PerforatedGridProofCountExact
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity PerforatedGridProofMaskClassifier

def marker (w h : Nat) (fx sw : Bool) : Cell :=
  denorm (3*(w:Int)) (3*(h:Int)) fx false sw (0,1)

noncomputable def classSets (H : Finset Cell) (w h : Nat) (fx sw : Bool) : Finset (Finset Cell) :=
  (optimumSets H).filter (fun D => marker w h fx sw∈D)

theorem class_mem (H D : Finset Cell) (w h : Nat) (fx sw : Bool) :
    D∈classSets H w h fx sw ↔ D∈optimumSets H ∧ marker w h fx sw∈D := by
  simp [classSets]

theorem markers_distinct (w h : Nat) (hw : 3≤w) (fx sw gx tw : Bool)
    (neq : (fx,sw)≠(gx,tw)) : marker w h fx sw≠marker w h gx tw := by
  cases fx <;> cases sw <;> cases gx <;> cases tw <;>
    simp [marker,denorm,Prod.mk.injEq] at neq ⊢ <;> omega

theorem marker_outer (w h : Nat) (fx sw : Bool) :
    let p:=marker w h fx sw
    (p.1=0 ∧ p.2%3=1) ∨ (p.1=3*(w:Int)-1 ∧ p.2%3=1) ∨
      (p.2=0 ∧ p.1%3=1) ∨ (p.2=3*(h:Int)-1 ∧ p.1%3=1) := by
  cases fx <;> cases sw <;> simp [marker,denorm] <;> omega

theorem markers_exclusive (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (small : D.card≤2*H.card+1)
    (fx sw gx tw : Bool) (neq : (fx,sw)≠(gx,tw))
    (a : marker w h fx sw∈D) (b : marker w h gx tw∈D) : False := by
  obtain ⟨hA,hE⟩:=frame_small_budget H D w h F hs hd small
  obtain ⟨⟨x,y⟩,ht,ha⟩:=frame_selected H D w h F hs hd hE .bottom
  have dt:=frameA_degree H w h F _ _ (hs ht) ha
  have da:=frame_outer_degree H w h F _ _ (hs a) (marker_outer w h fx sw)
  have db:=frame_outer_degree H w h F _ _ (hs b) (marker_outer w h gx tw)
  have hb : y=3*(h:Int)-1 ∨ y=3*(h:Int)-2 := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at ha
    omega
  have hh:=F.tall
  have ne1 : marker w h fx sw≠(x,y) := by
    cases fx <;> cases sw <;> simp [marker,denorm,Prod.mk.injEq] <;> omega
  have ne2 : marker w h gx tw≠(x,y) := by
    cases gx <;> cases tw <;> simp [marker,denorm,Prod.mk.injEq] <;> omega
  exact mask_three_defects H D _ _ _ a b ht (markers_distinct w h F.wide _ _ _ _ neq) ne1 ne2 da db dt hA

theorem classes_disjoint (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (fx sw gx tw : Bool) (neq : (fx,sw)≠(gx,tw)) :
    Disjoint (classSets H w h fx sw) (classSets H w h gx tw) := by
  rw [Finset.disjoint_left]
  intro D a b
  obtain ⟨e,ha⟩:=(class_mem H D w h fx sw).mp a
  obtain ⟨_,hb⟩:=(class_mem H D w h gx tw).mp b
  obtain ⟨hs,hd,_,hc⟩:=(mem_optimumSets H D).mp e
  exact markers_exclusive H D w h F hs hd (by omega) _ _ _ _ neq ha hb

theorem class_count (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h)
    (fx sw : Bool) :
    (classSets H w h fx sw).card =
      if newH sw w h=newW sw w h ∨ newH sw w h=newW sw w h+1 then w+h-3 else 0 := by
  classical
  let Q:=oriented H w h fx sw
  let W:=newW sw w h
  let T:=newH sw w h
  let N:=normSet (3*(w:Int)) (3*(h:Int)) fx false sw
  have fq : Frame Q W T := norm_frame H w h F fx false sw
  have fullq : Full Q W T := full_norm H w h full fx false sw
  have cq : Q.card=H.card := norm_card _ _ _ _ _ _
  let X : Int := if sw then (h:Int) else (w:Int)
  let Y : Int := if sw then (w:Int) else (h:Int)
  let a := if sw then false else fx
  let b := if sw then fx else false
  let R:=normSet (3*X) (3*Y) a b sw
  have back : normSet X Y a b sw Q=H := inverseSet _ _ _ _ _
  have rn : ∀ D : Finset Cell, R (N D)=D := by
    intro D
    unfold R N X Y a b
    have x : 3*(if sw then (h:Int) else (w:Int)) = if sw then 3*(h:Int) else 3*(w:Int) := by cases sw <;> rfl
    have y : 3*(if sw then (w:Int) else (h:Int)) = if sw then 3*(w:Int) else 3*(h:Int) := by cases sw <;> rfl
    rw [x,y]
    exact inverseSet _ _ _ _ _
  have nr : ∀ D : Finset Cell, N (R D)=D := by
    intro D
    ext p
    unfold N R
    rw [norm_mem,norm_mem]
    rcases p with ⟨x,y⟩
    cases fx <;> cases sw <;> simp [X,Y,a,b,denorm]
  have cardeq : (classSets H w h fx sw).card =
      ((optimumSets Q).filter (fun D => ((0,1):Cell)∈D)).card := by
    have e : (classSets H w h fx sw).image N =
        (optimumSets Q).filter (fun D => ((0,1):Cell)∈D) := by
      ext D
      simp only [Finset.mem_image,Finset.mem_filter]
      constructor
      · rintro ⟨E,he,rfl⟩
        obtain ⟨eo,em⟩:=(class_mem H E w h fx sw).mp he
        obtain ⟨hs,hd,hi,hc⟩:=(mem_optimumSets H E).mp eo
        refine ⟨(mem_optimumSets Q _).mpr ⟨norm_sub H E _ _ _ _ _ hs,
          norm_dom H E _ _ _ _ _ hd,norm_independent E _ _ _ _ _ hi,?_⟩,?_⟩
        · simpa [N,norm_card,cq] using hc
        · exact (norm_mem _ _ _ _ _ _ _).mpr em
      · rintro ⟨eo,em⟩
        obtain ⟨hs,hd,hi,hc⟩:=(mem_optimumSets Q D).mp eo
        have hs' := norm_sub Q D X Y a b sw hs
        have hd' := norm_dom Q D X Y a b sw hd
        rw [back] at hs' hd'
        have re : R D∈optimumSets H := (mem_optimumSets H _).mpr
          ⟨hs',hd',norm_independent _ _ _ _ _ _ hi,by simpa [R,norm_card,cq] using hc⟩
        have rm : marker w h fx sw∈R D := by
          apply (norm_mem (3*(w:Int)) (3*(h:Int)) fx false sw (R D) (0,1)).mp
          change (0,1)∈N (R D)
          rw [nr]
          exact em
        exact ⟨R D,(class_mem H _ w h fx sw).mpr ⟨re,rm⟩,nr D⟩
    rw [←e,Finset.card_image_of_injective]
    intro D E eq
    have z:=congrArg R eq
    simpa only [rn] using z
  rw [cardeq]
  change _ = if T=W ∨ T=W+1 then w+h-3 else 0
  by_cases asp : T=W ∨ T=W+1
  · rw [if_pos asp,normalized_count Q W T fq fullq asp]
    cases sw <;> simp [W,T,newW,newH] <;> omega
  · rw [if_neg asp]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D he
    obtain ⟨eo,em⟩:=Finset.mem_filter.mp he
    obtain ⟨hs,hd,_,hc⟩:=(mem_optimumSets Q D).mp eo
    have R' := routing_frame_west Q D W T fq hs hd (by omega) em
    have a':=aspect _ _ _ _ R'
    exact asp (by omega)

theorem full_count (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h) :
    (optimumSets H).card =
      if w=h then 4*(w+h-3) else if w=h+1 ∨ h=w+1 then 2*(w+h-3) else 0 := by
  classical
  let A:=classSets H w h false false
  let B:=classSets H w h false true
  let C:=classSets H w h true false
  let E:=classSets H w h true true
  have all : optimumSets H = (A∪B)∪(C∪E) := by
    ext D
    simp only [Finset.mem_union,A,B,C,E,class_mem]
    constructor
    · intro eo
      obtain ⟨hs,hd,_,hc⟩:=(mem_optimumSets H D).mp eo
      have e:=top_corner_defect H D w h F hs hd (by omega)
      simp [marker,denorm,show 3*(w:Int)-1-1=3*(w:Int)-2 by omega] at *
      tauto
    · tauto
  have ab : Disjoint A B := classes_disjoint H w h F _ _ _ _ (by decide)
  have ce : Disjoint C E := classes_disjoint H w h F _ _ _ _ (by decide)
  have ac : Disjoint A C := classes_disjoint H w h F _ _ _ _ (by decide)
  have ae : Disjoint A E := classes_disjoint H w h F _ _ _ _ (by decide)
  have bc : Disjoint B C := classes_disjoint H w h F _ _ _ _ (by decide)
  have be : Disjoint B E := classes_disjoint H w h F _ _ _ _ (by decide)
  have dj : Disjoint (A∪B) (C∪E) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    rcases Finset.mem_union.mp h1 with h1|h1 <;> rcases Finset.mem_union.mp h2 with h2|h2
    · exact (Finset.disjoint_left.mp ac) h1 h2
    · exact (Finset.disjoint_left.mp ae) h1 h2
    · exact (Finset.disjoint_left.mp bc) h1 h2
    · exact (Finset.disjoint_left.mp be) h1 h2
  rw [all,Finset.card_union_of_disjoint dj,Finset.card_union_of_disjoint ab,Finset.card_union_of_disjoint ce]
  dsimp only [A,B,C,E]
  rw [class_count H w h F full false false,class_count H w h F full false true,
    class_count H w h F full true false,class_count H w h F full true true]
  simp only [newW,newH]
  by_cases eq : w=h
  · simp [eq]
    omega
  · by_cases le : w=h+1
    · simp [eq,le,show ¬ h=w by omega,show ¬ h=w+1 by omega]
      split <;> omega
    · by_cases ge : h=w+1
      · simp [eq,ge,le,show ¬ h=w by omega]
        split <;> omega
      · simp [eq,le,ge,show ¬ h=w by omega]

#print axioms full_count
end PerforatedGridProofCountExact

end
