module

public import StripCert3IStep0
public import StripCert3IStep1
public import StripCert3IStep2
public import StripCert3IStep3
public import StripCert3IStep4
public import StripCert3IStep5
public import StripCert3IStep6
public import StripCert3IStep7
public import StripCert3IStep8
public import StripCert3IStep9
public import StripCert3IStep10
public import StripCert3IStep11
public import StripCert3IStep12
public import StripCert3IStep13
public import StripCert3IStep14
public import StripCert3IStep15
public import StripCert3IStep16
public import StripCert3IStep17
public import StripCert3IStep18
public import StripCert3IStep19
public import StripCert3IStep20
public import StripCert3IStep21
public import StripCert3IStep22
public import StripCert3IStep23

@[expose] public section

namespace PerforatedGridProofStripCert3I
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem run0 : groupedRun 3 true 0 = s0 := rfl
theorem run1 : groupedRun 3 true 1 = s3 := by
  rw [groupedRun, run0]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s0)) = s3
  rw [step0,step1,step2]
theorem run2 : groupedRun 3 true 2 = s6 := by
  rw [groupedRun, run1]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s3)) = s6
  rw [step3,step4,step5]
theorem run3 : groupedRun 3 true 3 = s9 := by
  rw [groupedRun, run2]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s6)) = s9
  rw [step6,step7,step8]
theorem run4 : groupedRun 3 true 4 = s12 := by
  rw [groupedRun, run3]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s9)) = s12
  rw [step9,step10,step11]
theorem run5 : groupedRun 3 true 5 = s15 := by
  rw [groupedRun, run4]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s12)) = s15
  rw [step12,step13,step14]
theorem run6 : groupedRun 3 true 6 = s18 := by
  rw [groupedRun, run5]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s15)) = s18
  rw [step15,step16,step17]
theorem run7 : groupedRun 3 true 7 = s21 := by
  rw [groupedRun, run6]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s18)) = s21
  rw [step18,step19,step20]
theorem run8 : groupedRun 3 true 8 = s24 := by
  rw [groupedRun, run7]
  change groupedStep 9 511 511 true 6 (groupedStep 9 365 511 true 0 (groupedStep 9 511 365 true 0 s21)) = s24
  rw [step21,step22,step23]
theorem fixed : groupedRun 3 true 7 = groupedRun 3 true 8 := by rw [run7,run8]; decide +kernel
theorem value : observe (groupedRun 3 true 7) = some (2,1152) := by rw [run7]; decide +kernel
theorem all (h : Nat) (hh : 7≤h) : observe (run 3 true h)=some (2,1152) := groupedFuture 3 true 7 fixed _ value h hh
theorem six : observe (run 3 true 6)=some (2,1152) := by rw [←groupedRun_exact,run6]; decide +kernel
theorem all6 (h : Nat) (hh : 6≤h) : observe (run 3 true h)=some (2,1152) := by
  by_cases e:h=6
  · subst h; exact six
  · exact all h (by omega)
theorem original (H : Finset Cell) (h : Nat) (hh : 6≤h) (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<3 ∧ 0≤y ∧ y<(h:Int)) : exactResult H true (6*h+2) 1152 := by
  simpa using transfer H 3 h true (by omega) full 1152 (all6 h hh)
theorem wrong : observe (groupedRun 3 true 7) ≠ some (2,1153) := by rw [value]; decide
#print axioms original
#print axioms wrong
end PerforatedGridProofStripCert3I

end
