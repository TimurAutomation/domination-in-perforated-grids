module

public import StripPlain

@[expose] public section

namespace PerforatedGridProofStripPlainNumeric
open PerforatedGridProofStripEnum
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem fixed1 : equal (run 1 true 4) (run 1 true 5)=true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem value1 : observe (run 1 true 4)=some (2,18) := by decide +kernel
theorem all1 (h : Nat) (hh : 4≤h) :
    observe (run 1 true h)=some (2,18) :=
  PerforatedGridProofStripPlain.future 1 true 4 fixed1 _ value1 h hh

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem wrong1 : observe (run 1 true 4)≠some (2,19) := by
  rw [value1]
  decide

#print axioms fixed1
#print axioms value1
#print axioms all1
#print axioms wrong1
end PerforatedGridProofStripPlainNumeric

end
