module

public import StripIndexed3OStep0
public import StripIndexed3OStep1
public import StripIndexed3OStep2
public import StripIndexed3OStep3
public import StripIndexed3OStep4
public import StripIndexed3OStep5
public import StripIndexed3OStep6
public import StripIndexed3OStep7
public import StripIndexed3OStep8
public import StripIndexed3OStep9
public import StripIndexed3OStep10
public import StripIndexed3OStep11
public import StripIndexed3OStep12
public import StripIndexed3OStep13
public import StripIndexed3OStep14
public import StripIndexed3OStep15
public import StripIndexed3OStep16
public import StripIndexed3OStep17
public import StripIndexed3OStep18
public import StripIndexed3OStep19
public import StripIndexed3OStep20
public import StripIndexed3OStep21
public import StripIndexed3OStep22
public import StripIndexed3OStep23
public import StripIndexed3OStep24
public import StripIndexed3OStep25
public import StripIndexed3OStep26
public import StripIndexed3OStep27
public import StripIndexed3OStep28
public import StripIndexed3OStep29

@[expose] public section

namespace PerforatedGridProofStripIndexed3O
open PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripTrie PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripIndexed PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem run0 (q:PerforatedGridProofStripRows.Key) : get (run 3 false 0) q=get s0 q := rfl
theorem run1 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 1) q=get s3 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 0)))) q=get s3 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run0 step0) step1) step2
theorem run2 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 2) q=get s6 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 1)))) q=get s6 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run1 step3) step4) step5
theorem run3 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 3) q=get s9 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 2)))) q=get s9 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run2 step6) step7) step8
theorem run4 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 4) q=get s12 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 3)))) q=get s12 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run3 step9) step10) step11
theorem run5 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 5) q=get s15 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 4)))) q=get s15 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run4 step12) step13) step14
theorem run6 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 6) q=get s18 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 5)))) q=get s18 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run5 step15) step16) step17
theorem run7 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 7) q=get s21 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 6)))) q=get s21 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run6 step18) step19) step20
theorem run8 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 8) q=get s24 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 7)))) q=get s24 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run7 step21) step22) step23
theorem run9 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 9) q=get s27 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 8)))) q=get s27 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run8 step24) step25) step26
theorem run10 : ∀ q:PerforatedGridProofStripRows.Key,get (run 3 false 10) q=get s30 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 9 511 511 false 6 (step 9 365 511 false 0 (step 9 511 365 false 0 (run 3 false 9)))) q=get s30 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run9 step27) step28) step29
theorem same : pack 9 s27=pack 9 s30 := by decide +kernel
theorem fixed (q:PerforatedGridProofStripRows.Key) : get (run 3 false 9) q=get (run 3 false 10) q := by
  rw [run9 q,run10 q]
  exact pack_eq_get 9 _ _ same q
theorem value : observe (run 3 false 9)=some (2,7098) := (observe_get_eq _ _ run9).trans (by decide +kernel)
theorem all (h:Nat) (hh:9≤h) : observe (run 3 false h)=some (2,7098) := future_get 3 false 9 fixed _ value h hh
theorem original (H : Finset Cell) (h : Nat) (hh : 9≤h) (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<3 ∧ 0≤y ∧ y<(h:Int)) : exactResult H false (6*h+2) 7098 := by
  simpa using transfer H 3 h false (by omega) full 7098 (all h hh)
theorem wrong : observe (run 3 false 9) ≠ some (2,7099) := by rw [value]; decide
#print axioms original
#print axioms wrong
end PerforatedGridProofStripIndexed3O

end
