module

public import FrameRelaxedBatch7

@[expose] public section

namespace PerforatedGridProofFrameADDR
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
theorem numeric : g280.tree=.leaf 75 := by decide +kernel
def partitionSort : Nat → Nat → List Nat → List Nat
  | 0, _, xs => xs
  | n+1, start, xs =>
    let cut := start + 2^n
    let p : Nat → Bool := fun x => x < cut
    partitionSort n start (xs.filter p) ++
      partitionSort n cut (xs.filter (fun x => !p x))

theorem partitionSort_perm (n start : Nat) (xs : List Nat) :
    (partitionSort n start xs).Perm xs := by
  induction n generalizing start xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    let p : Nat → Bool := fun x => x < start + 2^n
    change (partitionSort n start (xs.filter p) ++
      partitionSort n (start+2^n) (xs.filter (fun x => !p x))).Perm xs
    exact ((ih start _).append (ih _ _)).trans (List.filter_append_perm p xs)

theorem accounting : g280.leaves.Perm (List.range (baseList vs cs).length) := by
  have eq : partitionSort 10 0 g280.leaves = List.range (baseList vs cs).length := by decide +kernel
  rw [←eq]
  exact (partitionSort_perm 10 0 g280.leaves).symm
theorem lower : ∀ D : Finset Cell,D⊆block H → dominatesExcept H D R →
    (true=true → independent D) → 75≤D.card :=
  relaxed_lower vs H R true nd graphEq cs valid g280 75 numeric accounting
#print axioms lower
end PerforatedGridProofFrameADDR

end
