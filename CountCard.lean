module

public import CountExact
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace PerforatedGridProofCountExact
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity PerforatedGridProofMaskClassifier

noncomputable def optimumSets (H : Finset Cell) : Finset (Finset Cell) := by
  classical
  exact (block H).powerset.filter (fun D => dominatesMask H D ∧ independent D ∧ D.card=2*H.card+1)

theorem mem_optimumSets (H D : Finset Cell) :
    D∈optimumSets H ↔ D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+1 := by
  classical
  simp [optimumSets]

theorem full_witness (H : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h)
    (asp : h=w ∨ h=w+1) (k : Nat) (lo : 1≤k) (hi : k<w+h-2) :
    coverAt H k∈optimumSets H ∧ (0,1)∈coverAt H k := by
  have ex:=full_sources_sinks H w h F full
  obtain ⟨hs,hd,hi',hc,west⟩:=threshold_construct H w h F ex.1 ex.2 asp
    (full_stairs H w h full) k (by omega)
    ((full_support_interval H w h F full asp k (by omega)).mpr ⟨lo,hi⟩)
  exact ⟨(mem_optimumSets H _).mpr ⟨hs,hd,hi',hc⟩,west⟩

theorem coverAt_threshold_bits (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (asp : h=w ∨ h=w+1) (k : Nat) (hk : k≤w+h-2)
    (j : Nat) (hj : j≤w+h-2) :
    incoming (coverAt H k) j=(if j≤k then 1 else 0) := by
  have pk:=path_all H w h F asp (full_stairs H w h full) k hk
  have pj:=path_all H w h F asp (full_stairs H w h full) j hj
  let a : Int := (j/2:Nat)
  have ja : 2*a+(j%2:Nat)=(j:Int) := by dsimp [a]; omega
  by_cases ev : j%2=0
  · have ph : (a,a)∈H := by simpa [pathCell,a,ev] using pj
    have me : (3*a,3*a+1)∈coverAt H k ↔ j≤k := by
      rw [coverAt_mem H k pk]
      have e1 : (3*a)/3=a := by omega
      have e2 : (3*a+1)/3=a := by omega
      have e3 : (3*a)%3=0 := by omega
      have e4 : (3*a+1)%3=1 := by omega
      rw [e1,e2,e3,e4]
      simp [ph,patAt]
      omega
    simp only [incoming,ev,if_pos rfl]
    change sel (coverAt H k) (3*a) (3*a+1)=_
    simp [sel,me]
  · have od : j%2=1 := by omega
    have ph : (a,a+1)∈H := by simpa [pathCell,a,od] using pj
    have me : (3*a+1,3*(a+1))∈coverAt H k ↔ j≤k := by
      rw [coverAt_mem H k pk]
      have e1 : (3*a+1)/3=a := by omega
      have e2 : (3*(a+1))/3=a+1 := by omega
      have e3 : (3*a+1)%3=1 := by omega
      have e4 : (3*(a+1))%3=0 := by omega
      rw [e1,e2,e3,e4]
      simp [ph,patAt]
      omega
    simp only [incoming,if_neg ev]
    change sel (coverAt H k) (3*a+1) (3*(a+1))=_
    simp [sel,me]

theorem coverAt_injOn (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (asp : h=w ∨ h=w+1) (k l : Nat)
    (hk : k≤w+h-2) (hl : l≤w+h-2) (eq : coverAt H k=coverAt H l) : k=l := by
  by_contra ne
  by_cases lt : k<l
  · have a:=coverAt_threshold_bits H w h F full asp k hk l hl
    have b:=coverAt_threshold_bits H w h F full asp l hl l hl
    rw [eq] at a
    simp [show ¬ l≤k by omega] at a
    simp at b
    omega
  · have a:=coverAt_threshold_bits H w h F full asp k hk k hk
    have b:=coverAt_threshold_bits H w h F full asp l hl k hk
    rw [eq] at a
    simp at a
    simp [show ¬ k≤l by omega] at b
    omega

theorem normalized_count (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (asp : h=w ∨ h=w+1) :
    ((optimumSets H).filter (fun D => ((0,1):Cell)∈D)).card=w+h-3 := by
  classical
  have eq : (optimumSets H).filter (fun D => ((0,1):Cell)∈D) =
      (Finset.range (w+h-3)).image (fun k=>coverAt H (k+1)) := by
    ext D
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hd,west⟩
      obtain ⟨hs,hdom,hi,hc⟩:=(mem_optimumSets H D).mp hd
      obtain ⟨k,lo,high,eq⟩:=normalized_cover_complete H D w h F full hs hdom hi (by omega) west
      refine ⟨k-1,by omega,?_⟩
      have e : k-1+1=k := by omega
      rw [e]
      exact eq.symm
    · rintro ⟨k,hk,rfl⟩
      exact full_witness H w h F full asp (k+1) (by omega) (by omega)
  rw [eq]
  calc
    _ = (Finset.range (w+h-3)).card := by
      apply Finset.card_image_iff.mpr
      intro k hk l hl he
      have a:=Finset.mem_range.mp hk
      have b:=Finset.mem_range.mp hl
      have e:=coverAt_injOn H w h F full asp (k+1) (l+1) (by omega) (by omega) he
      omega
    _ = w+h-3 := Finset.card_range _

#print axioms normalized_count
end PerforatedGridProofCountExact

end
