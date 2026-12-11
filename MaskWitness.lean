module

public import MaskClassifier

@[expose] public section

namespace PerforatedGridProofMaskClassifier
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear PerforatedGridProofCountRigidity

/-- Local cell membership for the constructed cover. -/
theorem coverAt_local (H : Finset Cell) (k : Nat) (path : pathCell k∈H)
    (a b u v : Int) (hp : (a,b)∈H)
    (hu : 0≤u ∧ u<3) (hv : 0≤v ∧ v<3) (pat : patAt k a b u v) :
    (3*a+u,3*b+v)∈coverAt H k := by
  rw [coverAt_mem H k path]
  have e1 : (3*a+u)/3=a := by omega
  have e2 : (3*b+v)/3=b := by omega
  have e3 : (3*a+u)%3=u := by omega
  have e4 : (3*b+v)%3=v := by omega
  rw [e1,e2,e3,e4]
  exact ⟨hp,pat⟩

set_option maxHeartbeats 1000000 in
/-- Local sufficient conditions for the staircase construction. This theorem
    does not invoke a solver or assume independence of an unknown solution. -/
theorem coverAt_dominates_local (H : Finset Cell) (k : Nat) (path : pathCell k∈H)
    (Apre : ∀ a : Int, (a,a)∈H → (k:Int)<2*a → (a,a-1)∈H ∧ (a-1,a)∈H)
    (Apost : ∀ a : Int, (a,a)∈H → 2*a<(k:Int) → (a+1,a)∈H ∧ (a,a+1)∈H)
    (Bpre : ∀ a : Int, (a,a+1)∈H → (k:Int)<2*a+1 → (a-1,a+1)∈H ∧ (a,a)∈H)
    (Bpost : ∀ a : Int, (a,a+1)∈H → 2*a+1<(k:Int) → (a,a+2)∈H ∧ (a+1,a+1)∈H)
    (off : ∀ a b : Int, (a,b)∈H → b≠a → b≠a+1 →
      ((a-1,b)∈H ∨ (a,b-1)∈H) ∧ ((a+1,b)∈H ∨ (a,b+1)∈H)) :
    dominatesMask H (coverAt H k) := by
  rintro ⟨x,y⟩ hp
  have hm:=(block_mem H x y).mp hp
  let a := x/3
  let b := y/3
  have hH : (a,b)∈H := hm.1
  have ex : x=3*a+x%3 := by dsimp [a]; omega
  have ey : y=3*b+y%3 := by dsimp [b]; omega
  have cases : (x%3=0 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=2) ∨
    (x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=0) ∨
    (x%3=0 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=2) ∨
    (x%3=2 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=0) := by omega
  have reach : ∀ c d u v : Int, (c,d)∈H →
      (0≤u ∧ u<3) → (0≤v ∧ v<3) → patAt k c d u v →
      hit (x,y) (3*c+u,3*d+v) → ∃ q∈coverAt H k, hit (x,y) q := by
    intro c d u v hh hu hv pp he
    exact ⟨_,coverAt_local H k path c d u v hh hu hv pp,he⟩
  by_cases isA : b=a
  · have hA : (a,a)∈H := by simpa only [isA] using hH
    by_cases lo : (k:Int)<2*a
    · have sup:=Apre a hA lo
      rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
      · apply reach a (a-1) 0 2 sup.1 (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a a 1 2 hA (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a a 1 2 hA (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a a 2 0 hA (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach (a-1) a 2 1 sup.2 (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a a 1 2 hA (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a a 2 0 hA (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a a 2 0 hA (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
    · by_cases hi : 2*a<(k:Int)
      · have sup:=Apost a hA hi
        rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
        · apply reach a a 0 1 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach (a+1) a 0 2 sup.1 (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 0 1 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 2 0 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 0 1 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (a+1) 1 0 sup.2 (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 2 0 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 2 0 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · have eqk : (k:Int)=2*a := by omega
        rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
        · apply reach a a 0 1 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 1 2 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 0 1 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 2 0 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 0 1 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 1 2 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 2 0 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 2 0 hA (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
  · by_cases isB : b=a+1
    · have hB : (a,a+1)∈H := by simpa only [isB] using hH
      by_cases lo : (k:Int)<2*a+1
      · have sup:=Bpre a hB lo
        rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
        · apply reach (a-1) (a+1) 2 0 sup.1 (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (a+1) 2 1 hB (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (a+1) 0 2 hB (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (a+1) 2 1 hB (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (a+1) 0 2 hB (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (a+1) 0 2 hB (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (a+1) 2 1 hB (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a a 1 2 sup.2 (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · by_cases hi : 2*a+1<(k:Int)
        · have sup:=Bpost a hB hi
          rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
          · apply reach a (a+1) 1 0 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+2) 2 0 sup.1 (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 0 2 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 1 0 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 0 2 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 0 2 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach (a+1) (a+1) 0 1 sup.2 (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 1 0 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · have eqk : (k:Int)=2*a+1 := by omega
          rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
          · apply reach a (a+1) 1 0 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 2 1 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 0 2 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 1 0 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 0 2 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 0 2 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 2 1 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
          · apply reach a (a+1) 1 0 hB (by decide) (by decide)
            · unfold patAt; omega
            · simp only [hit,adjacent,Prod.mk.injEq]; omega
    · have sup:=off a b hH isA isB
      rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
      · rcases sup.1 with hw|hn
        · apply reach (a-1) b 2 0 hw (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (b-1) 0 2 hn (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · rcases sup.2 with he|hs
        · apply reach (a+1) b 0 2 he (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
        · apply reach a (b+1) 2 0 hs (by decide) (by decide)
          · unfold patAt; omega
          · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a b 0 2 hH (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a b 2 0 hH (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a b 0 2 hH (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a b 0 2 hH (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a b 2 0 hH (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega
      · apply reach a b 2 0 hH (by decide) (by decide)
        · unfold patAt; omega
        · simp only [hit,adjacent,Prod.mk.injEq]; omega

#print axioms coverAt_dominates_local

end PerforatedGridProofMaskClassifier

end
