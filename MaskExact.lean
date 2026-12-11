module

public import MaskWitness

@[expose] public section

namespace PerforatedGridProofMaskClassifier
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity

def Threshold (H : Finset Cell) (w h : Nat) : Prop :=
  (h=w ∨ h=w+1) ∧
  (∀ i : Nat, i<w → i<h → ((i:Int),(i:Int))∈H ∧
    (i+1<h → ((i:Int),(i:Int)+1)∈H)) ∧
  ∃ k≤w+h-2, ∀ j≤w+h-2, (beforeHole H j → j≤k) ∧ (afterHole H j → k≤j)

theorem path_all (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (asp : h=w ∨ h=w+1)
    (stairs : ∀ i : Nat, i<w → i<h → ((i:Int),(i:Int))∈H ∧
      (i+1<h → ((i:Int),(i:Int)+1)∈H)) :
    ∀ j≤w+h-2, pathCell j∈H := by
  intro j hj
  have hw:=F.wide
  have hh:=F.tall
  have hi : j/2<w := by omega
  have hi' : j/2<h := by omega
  by_cases ev : j%2=0
  · simpa [pathCell,ev] using (stairs (j/2) hi hi').1
  · have od : j%2=1 := by omega
    have hb : j/2+1<h := by omega
    simpa [pathCell,od] using (stairs (j/2) hi hi').2 hb

theorem threshold_construct (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (src : sources H={(0,0)}) (snk : sinks H={((w:Int)-1,(h:Int)-1)})
    (asp : h=w ∨ h=w+1)
    (stairs : ∀ i : Nat, i<w → i<h → ((i:Int),(i:Int))∈H ∧
      (i+1<h → ((i:Int),(i:Int)+1)∈H))
    (k : Nat) (hk : k≤w+h-2)
    (thr : ∀ j≤w+h-2, (beforeHole H j → j≤k) ∧ (afterHole H j → k≤j)) :
    coverAt H k⊆block H ∧ dominatesMask H (coverAt H k) ∧
    independent (coverAt H k) ∧ (coverAt H k).card=2*H.card+1 ∧ (0,1)∈coverAt H k := by
  have pa:=path_all H w h F asp stairs
  have pk:=pa k hk
  have hw:=F.wide
  have hh:=F.tall
  refine ⟨coverAt_subset H k pk,?_,coverAt_independent H k pk,coverAt_card H k,?_⟩
  · apply coverAt_dominates_local H k pk
    · intro a ha hrel
      have bd:=F.bounded _ _ ha
      let j : Nat := 2*a.toNat+0
      have jc : (j:Int)=2*a := by dsimp [j]; omega
      have jh : j≤w+h-2 := by omega
      have jp : j%2=0 := by dsimp [j]; omega
      have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
      constructor
      · by_contra miss
        have hole : beforeHole H j := by
          unfold beforeHole
          rw [ja,jp]
          simp only [if_pos rfl]
          exact miss
        have contra:=(thr j jh).1 hole
        omega
      · have nb : j-1≤w+h-2 := by omega
        have pm:=pa (j-1) nb
        have eq : pathCell (j-1)=(a-1,a) := by
          unfold pathCell
          apply Prod.ext <;> dsimp <;> omega
        exact eq ▸ pm
    · intro a ha hrel
      have bd:=F.bounded _ _ ha
      let j : Nat := 2*a.toNat+0
      have jc : (j:Int)=2*a := by dsimp [j]; omega
      have jh : j≤w+h-2 := by omega
      have jp : j%2=0 := by dsimp [j]; omega
      have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
      constructor
      · by_contra miss
        have hole : afterHole H j := by
          unfold afterHole
          rw [ja,jp]
          simp only [if_pos rfl]
          exact miss
        have contra:=(thr j jh).2 hole
        omega
      · have nb : j+1≤w+h-2 := by omega
        have pm:=pa (j+1) nb
        have eq : pathCell (j+1)=(a,a+1) := by
          unfold pathCell
          apply Prod.ext <;> dsimp <;> omega
        exact eq ▸ pm
    · intro a ha hrel
      have bd:=F.bounded _ _ ha
      let j : Nat := 2*a.toNat+1
      have jc : (j:Int)=2*a+1 := by dsimp [j]; omega
      have jh : j≤w+h-2 := by omega
      have jp : j%2=1 := by dsimp [j]; omega
      have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
      constructor
      · by_contra miss
        have hole : beforeHole H j := by
          unfold beforeHole
          rw [ja,jp]
          simp only [if_neg (by decide : (1:Nat)≠0)]
          exact miss
        have contra:=(thr j jh).1 hole
        omega
      · have nb : j-1≤w+h-2 := by omega
        have pm:=pa (j-1) nb
        have eq : pathCell (j-1)=(a,a) := by
          unfold pathCell
          apply Prod.ext <;> dsimp <;> omega
        exact eq ▸ pm
    · intro a ha hrel
      have bd:=F.bounded _ _ ha
      let j : Nat := 2*a.toNat+1
      have jc : (j:Int)=2*a+1 := by dsimp [j]; omega
      have jh : j≤w+h-2 := by omega
      have jp : j%2=1 := by dsimp [j]; omega
      have ja : ((j/2:Nat):Int)=a := by dsimp [j]; omega
      constructor
      · by_contra miss
        have hole : afterHole H j := by
          unfold afterHole
          rw [ja,jp]
          simp only [if_neg (by decide : (1:Nat)≠0)]
          exact miss
        have contra:=(thr j jh).2 hole
        omega
      · have nb : j+1≤w+h-2 := by omega
        have pm:=pa (j+1) nb
        have eq : pathCell (j+1)=(a+1,a+1) := by
          unfold pathCell
          apply Prod.ext <;> dsimp <;> omega
        exact eq ▸ pm
    · intro a b hab neq neq'
      constructor
      · by_contra miss
        push_neg at miss
        have hs : (a,b)∈sources H := (sources_mem H a b).2 ⟨hab,miss.1,miss.2⟩
        rw [src] at hs
        have he:=Finset.mem_singleton.mp hs
        have h1:=congrArg Prod.fst he
        have h2:=congrArg Prod.snd he
        dsimp at h1 h2
        omega
      · by_contra miss
        push_neg at miss
        have hs : (a,b)∈sinks H := (sinks_mem H a b).2 ⟨hab,miss.1,miss.2⟩
        rw [snk] at hs
        have he:=Finset.mem_singleton.mp hs
        have h1:=congrArg Prod.fst he
        have h2:=congrArg Prod.snd he
        dsimp at h1 h2
        omega
  · have hz : (0,0)∈H := by simpa [pathCell] using pa 0 (by omega)
    have pp : patAt k 0 0 0 1 := by unfold patAt; omega
    simpa using coverAt_local H k pk 0 0 0 1 hz (by omega) (by omega) pp

theorem threshold_iff_normalized (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (src : sources H={(0,0)}) (snk : sinks H={((w:Int)-1,(h:Int)-1)}) :
    (∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ D.card≤2*H.card+1 ∧ (0,1)∈D)
    ↔ Threshold H w h := by
  constructor
  · rintro ⟨D,hs,hd,small,west⟩
    exact mask_threshold_necessary H D w h F hs hd small west
  · rintro ⟨asp,stairs,k,hk,thr⟩
    obtain ⟨hs,hd,_,hc,west⟩:=threshold_construct H w h F src snk asp stairs k hk thr
    exact ⟨coverAt H k,hs,hd,by omega,west⟩

#print axioms threshold_iff_normalized
end PerforatedGridProofMaskClassifier

end
