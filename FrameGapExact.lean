module

public import FrameGapWitnessChunked
public import FrameRelOFinal
public import FrameRelIFinal

@[expose] public section

namespace M11FrameGap
open M11Geometry M11General
set_option maxHeartbeats 18000000
set_option maxRecDepth 32768

theorem exact_minima :
    (∃ D : Finset Cell, D ⊆ block H ∧ dominatesMask H D ∧ D.card = 74) ∧
    (∀ D : Finset Cell, D ⊆ block H → dominatesMask H D → 74 ≤ D.card) ∧
    (∃ D : Finset Cell, D ⊆ block H ∧ dominatesMask H D ∧ independent D ∧ D.card = 75) ∧
    (∀ D : Finset Cell, D ⊆ block H → dominatesMask H D → independent D → 75 ≤ D.card) := by
  refine ⟨⟨ordinary,ordinary_witness⟩,?_,⟨indep,independent_witness⟩,?_⟩
  · intro D hs hd
    rw [hEq] at hs hd
    exact M11FrameADDO.lower D hs hd (by intro h; cases h)
  · intro D hs hd hi
    rw [hEq] at hs hd
    exact M11FrameADDI.lower D hs hd (fun _ => hi)

#print axioms exact_minima
end M11FrameGap

end
