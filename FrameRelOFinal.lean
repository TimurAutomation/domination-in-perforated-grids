module

public import FrameRelO17

@[expose] public section

namespace PerforatedGridProofFrameADDO
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofDecisionElim
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
open PerforatedGridProofFrameADD
theorem numeric : g280.tree=.leaf 74 := by decide +kernel
theorem accounting : g280.leaves.Perm (List.range (baseList vs cs).length) := by decide +kernel
theorem lower : ∀ D : Finset Cell,D⊆block H → dominatesMask H D →
    (false=true → independent D) → 74≤D.card :=
  graph_lower vs H false nd graphEq cs valid g280 74 numeric accounting
#print axioms lower
end PerforatedGridProofFrameADDO

end
