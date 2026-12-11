module

public import StripIndexed4IStep0
public import StripIndexed4IStep1
public import StripIndexed4IStep2
public import StripIndexed4IStep3
public import StripIndexed4IStep4
public import StripIndexed4IStep5
public import StripIndexed4IStep6
public import StripIndexed4IStep7
public import StripIndexed4IStep8
public import StripIndexed4IStep9
public import StripIndexed4IStep10
public import StripIndexed4IStep11
public import StripIndexed4IStep12
public import StripIndexed4IStep13
public import StripIndexed4IStep14
public import StripIndexed4IStep15
public import StripIndexed4IStep16
public import StripIndexed4IStep17
public import StripIndexed4IStep18
public import StripIndexed4IStep19
public import StripIndexed4IStep20
public import StripIndexed4IStep21
public import StripIndexed4IStep22
public import StripIndexed4IStep23
public import StripIndexed4IStep24
public import StripIndexed4IStep25
public import StripIndexed4IStep26

@[expose] public section

namespace PerforatedGridProofStripIndexed4I
open PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripTrie PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripIndexed PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem run0 (q:PerforatedGridProofStripRows.Key) : get (run 4 true 0) q=get s0 q := rfl
theorem run1 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 1) q=get s3 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 0)))) q=get s3 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run0 step0) step1) step2
theorem run2 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 2) q=get s6 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 1)))) q=get s6 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run1 step3) step4) step5
theorem run3 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 3) q=get s9 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 2)))) q=get s9 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run2 step6) step7) step8
theorem run4 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 4) q=get s12 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 3)))) q=get s12 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run3 step9) step10) step11
theorem run5 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 5) q=get s15 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 4)))) q=get s15 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run4 step12) step13) step14
theorem run6 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 6) q=get s18 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 5)))) q=get s18 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run5 step15) step16) step17
theorem run7 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 7) q=get s21 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 6)))) q=get s21 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run6 step18) step19) step20
theorem run8 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 8) q=get s24 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 7)))) q=get s24 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run7 step21) step22) step23
theorem run9 : ∀ q:PerforatedGridProofStripRows.Key,get (run 4 true 9) q=get s27 q := by
  rw [run]
  change ∀ q:PerforatedGridProofStripRows.Key,get (step 12 4095 4095 true 8 (step 12 2925 4095 true 0 (step 12 4095 2925 true 0 (run 4 true 8)))) q=get s27 q
  exact step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ (step_chain _ _ _ _ _ _ _ _ run8 step24) step25) step26
theorem same : pack 12 s24=pack 12 s27 := by decide +kernel
theorem fixed (q:PerforatedGridProofStripRows.Key) : get (run 4 true 8) q=get (run 4 true 9) q := by
  rw [run8 q,run9 q]
  exact pack_eq_get 12 _ _ same q
theorem value : observe (run 4 true 8)=some (2,4608) := (observe_get_eq _ _ run8).trans (by decide +kernel)
theorem all (h:Nat) (hh:8≤h) : observe (run 4 true h)=some (2,4608) := future_get 4 true 8 fixed _ value h hh
theorem seven : observe (run 4 true 7)=some (2,4608) := (observe_get_eq _ _ run7).trans (by decide +kernel)
theorem all7 (h:Nat) (hh:7≤h) : observe (run 4 true h)=some (2,4608) := by
  by_cases e:h=7
  · subst h; exact seven
  · exact all h (by omega)
theorem original (H : Finset Cell) (h : Nat) (hh: 7≤h) (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<4 ∧ 0≤y ∧ y<(h:Int)) : exactResult H true (8*h+2) 4608 := by
  simpa using transfer H 4 h true (by omega) full 4608 (all7 h hh)
theorem wrong : observe (run 4 true 8) ≠ some (2,4609) := by rw [value]; decide
#print axioms original
#print axioms wrong
end PerforatedGridProofStripIndexed4I

end
