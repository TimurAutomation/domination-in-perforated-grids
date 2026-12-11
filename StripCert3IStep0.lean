module

public import StripCert3IData

@[expose] public section

namespace PerforatedGridProofStripCert3I
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts0_0 : List (Nat × Nat) := [(0,0),(1,1),(2,1),(4,1),(5,2),(8,1),(9,2),(10,2)]
def out0_0 : Plain := []
theorem part0_0 : opts0_0.flatMap (bucket 9 511 365 true 0 s0) = out0_0 := by decide +kernel
def opts0_1 : List (Nat × Nat) := [(16,1),(17,2),(18,2),(20,2),(21,3),(32,1),(33,2),(34,2)]
def out0_1 : Plain := []
theorem part0_1 : opts0_1.flatMap (bucket 9 511 365 true 0 s0) = out0_1 := by decide +kernel
def opts0_2 : List (Nat × Nat) := [(36,2),(37,3),(40,2),(41,3),(42,3),(64,1),(65,2),(66,2)]
def out0_2 : Plain := []
theorem part0_2 : opts0_2.flatMap (bucket 9 511 365 true 0 s0) = out0_2 := by decide +kernel
def opts0_3 : List (Nat × Nat) := [(68,2),(69,3),(72,2),(73,3),(74,3),(80,2),(81,3),(82,3)]
def out0_3 : Plain := [((73,256),(3,1)),((74,256),(3,1)),((81,260),(3,1)),((82,256),(3,1))]
theorem part0_3 : opts0_3.flatMap (bucket 9 511 365 true 0 s0) = out0_3 := by decide +kernel
def opts0_4 : List (Nat × Nat) := [(84,3),(85,4),(128,1),(129,2),(130,2),(132,2),(133,3),(136,2)]
def out0_4 : Plain := [((84,257),(3,1)),((85,256),(4,1))]
theorem part0_4 : opts0_4.flatMap (bucket 9 511 365 true 0 s0) = out0_4 := by decide +kernel
def opts0_5 : List (Nat × Nat) := [(137,3),(138,3),(144,2),(145,3),(146,3),(148,3),(149,4),(160,2)]
def out0_5 : Plain := [((137,32),(3,1)),((138,32),(3,1)),((145,4),(3,1)),((146,0),(3,1)),((148,1),(3,1)),((149,0),(4,1))]
theorem part0_5 : opts0_5.flatMap (bucket 9 511 365 true 0 s0) = out0_5 := by decide +kernel
def opts0_6 : List (Nat × Nat) := [(161,3),(162,3),(164,3),(165,4),(168,3),(169,4),(170,4),(256,1)]
def out0_6 : Plain := [((161,12),(3,1)),((162,8),(3,1)),((164,1),(3,1)),((165,0),(4,1)),((169,0),(4,1)),((170,0),(4,1))]
theorem part0_6 : opts0_6.flatMap (bucket 9 511 365 true 0 s0) = out0_6 := by decide +kernel
def opts0_7 : List (Nat × Nat) := [(257,2),(258,2),(260,2),(261,3),(264,2),(265,3),(266,3),(272,2)]
def out0_7 : Plain := [((265,96),(3,1)),((266,96),(3,1))]
theorem part0_7 : opts0_7.flatMap (bucket 9 511 365 true 0 s0) = out0_7 := by decide +kernel
def opts0_8 : List (Nat × Nat) := [(273,3),(274,3),(276,3),(277,4),(288,2),(289,3),(290,3),(292,3)]
def out0_8 : Plain := [((273,68),(3,1)),((274,64),(3,1)),((276,65),(3,1)),((277,64),(4,1)),((289,12),(3,1)),((290,8),(3,1)),((292,1),(3,1))]
theorem part0_8 : opts0_8.flatMap (bucket 9 511 365 true 0 s0) = out0_8 := by decide +kernel
def opts0_9 : List (Nat × Nat) := [(293,4),(296,3),(297,4),(298,4),(320,2),(321,3),(322,3),(324,3)]
def out0_9 : Plain := [((293,0),(4,1)),((297,0),(4,1)),((298,0),(4,1))]
theorem part0_9 : opts0_9.flatMap (bucket 9 511 365 true 0 s0) = out0_9 := by decide +kernel
def opts0_10 : List (Nat × Nat) := [(325,4),(328,3),(329,4),(330,4),(336,3),(337,4),(338,4),(340,4)]
def out0_10 : Plain := [((329,0),(4,1)),((330,0),(4,1)),((337,4),(4,1)),((338,0),(4,1)),((340,1),(4,1))]
theorem part0_10 : opts0_10.flatMap (bucket 9 511 365 true 0 s0) = out0_10 := by decide +kernel
def opts0_11 : List (Nat × Nat) := [(341,5)]
def out0_11 : Plain := [((341,0),(5,1))]
theorem part0_11 : opts0_11.flatMap (bucket 9 511 365 true 0 s0) = out0_11 := by decide +kernel
theorem opt0 : opts 9 511 true = opts0_0 ++ opts0_1 ++ opts0_2 ++ opts0_3 ++ opts0_4 ++ opts0_5 ++ opts0_6 ++ opts0_7 ++ opts0_8 ++ opts0_9 ++ opts0_10 ++ opts0_11 := by decide +kernel
theorem out_eq0 : out0_0 ++ out0_1 ++ out0_2 ++ out0_3 ++ out0_4 ++ out0_5 ++ out0_6 ++ out0_7 ++ out0_8 ++ out0_9 ++ out0_10 ++ out0_11 = s1 := by decide +kernel
theorem step0 : groupedStep 9 511 365 true 0 s0 = s1 := by
  unfold groupedStep
  rw [opt0]
  simp only [List.flatMap_append, part0_0, part0_1, part0_2, part0_3, part0_4, part0_5, part0_6, part0_7, part0_8, part0_9, part0_10, part0_11]
  exact out_eq0
#print axioms step0
end PerforatedGridProofStripCert3I

end
