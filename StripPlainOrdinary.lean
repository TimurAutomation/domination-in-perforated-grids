module

public import StripPlain

@[expose] public section

namespace PerforatedGridProofStripPlainOrdinary
open PerforatedGridProofStripEnum
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem fixed : equal (run 1 false 4) (run 1 false 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem value : observe (run 1 false 4)=some (2,98) := by decide +kernel
theorem all (h : Nat) (hh : 4≤h) :
    observe (run 1 false h)=some (2,98) :=
  PerforatedGridProofStripPlain.future 1 false 4 fixed _ value h hh
theorem wrong : observe (run 1 false 4)≠some (2,99) := by
  rw [value]
  decide
#print axioms fixed
#print axioms value
#print axioms all
#print axioms wrong
end PerforatedGridProofStripPlainOrdinary

end
