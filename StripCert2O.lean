import StripCert2OStep0
import StripCert2OStep1
import StripCert2OStep2
import StripCert2OStep3
import StripCert2OStep4
import StripCert2OStep5
import StripCert2OStep6
import StripCert2OStep7
import StripCert2OStep8
import StripCert2OStep9
import StripCert2OStep10
import StripCert2OStep11
import StripCert2OStep12
import StripCert2OStep13
import StripCert2OStep14
import StripCert2OStep15
import StripCert2OStep16
import StripCert2OStep17
import StripCert2OStep18
import StripCert2OStep19
import StripCert2OStep20
import StripCert2OStep21
import StripCert2OStep22
import StripCert2OStep23
namespace M11StripCert2O
open M11StripBuckets M11StripPrecompute M11StripEnum M11StripResults M11Geometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem run0 : groupedRun 2 false 0 = s0 := rfl
theorem run1 : groupedRun 2 false 1 = s3 := by
  rw [groupedRun, run0]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s0)) = s3
  rw [step0,step1,step2]
theorem run2 : groupedRun 2 false 2 = s6 := by
  rw [groupedRun, run1]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s3)) = s6
  rw [step3,step4,step5]
theorem run3 : groupedRun 2 false 3 = s9 := by
  rw [groupedRun, run2]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s6)) = s9
  rw [step6,step7,step8]
theorem run4 : groupedRun 2 false 4 = s12 := by
  rw [groupedRun, run3]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s9)) = s12
  rw [step9,step10,step11]
theorem run5 : groupedRun 2 false 5 = s15 := by
  rw [groupedRun, run4]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s12)) = s15
  rw [step12,step13,step14]
theorem run6 : groupedRun 2 false 6 = s18 := by
  rw [groupedRun, run5]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s15)) = s18
  rw [step15,step16,step17]
theorem run7 : groupedRun 2 false 7 = s21 := by
  rw [groupedRun, run6]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s18)) = s21
  rw [step18,step19,step20]
theorem run8 : groupedRun 2 false 8 = s24 := by
  rw [groupedRun, run7]
  change groupedStep 6 63 63 false 4 (groupedStep 6 45 63 false 0 (groupedStep 6 63 45 false 0 s21)) = s24
  rw [step21,step22,step23]
theorem fixed : groupedRun 2 false 7 = groupedRun 2 false 8 := by rw [run7,run8]; decide +kernel
theorem value : observe (groupedRun 2 false 7) = some (2,992) := by rw [run7]; decide +kernel
theorem all (h : Nat) (hh : 7≤h) : observe (run 2 false h)=some (2,992) := groupedFuture 2 false 7 fixed _ value h hh
theorem original (H : Finset Cell) (h : Nat) (hh : 7≤h) (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<2 ∧ 0≤y ∧ y<(h:Int)) : exactResult H false (4*h+2) 992 := by
  simpa using transfer H 2 h false (by omega) full 992 (all h hh)
theorem wrong : observe (groupedRun 2 false 7) ≠ some (2,993) := by rw [value]; decide
#print axioms original
#print axioms wrong
end M11StripCert2O
