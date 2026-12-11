module

public import StripAggregate

@[expose] public section

namespace PerforatedGridProofStripWidthTwo
open PerforatedGridProofStripEnum PerforatedGridProofStripPlain

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem fixed : equal (run 2 true 5) (run 2 true 6)=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem value : observe (run 2 true 5)=some (2,128) := by decide +kernel

theorem all (h : Nat) (hh : 5≤h) :
    observe (run 2 true h)=some (2,128) :=
  PerforatedGridProofStripPlain.future 2 true 5 fixed _ value h hh

theorem explicit_paths (h : Nat) (hh : 5≤h) :
    observe (PerforatedGridProofStripAggregate.rawRun 2 true h)=some (2,128) := by
  rw [←PerforatedGridProofStripAggregate.run_observe_exact]
  exact all h hh

theorem wrong : observe (run 2 true 5)≠some (2,129) := by
  rw [value]
  decide

#print axioms fixed
#print axioms value
#print axioms explicit_paths
#print axioms wrong
end PerforatedGridProofStripWidthTwo

end
