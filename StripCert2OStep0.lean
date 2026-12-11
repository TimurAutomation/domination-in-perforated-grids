module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts0_0 : List (Nat × Nat) := [(0,0),(1,1),(2,1),(3,2),(4,1),(5,2),(6,2),(7,3)]
def out0_0 : Plain := []
theorem part0_0 : opts0_0.flatMap (bucket 6 63 45 false 0 s0) = out0_0 := by decide +kernel
def opts0_1 : List (Nat × Nat) := [(8,1),(9,2),(10,2),(11,3),(12,2),(13,3),(14,3),(15,4)]
def out0_1 : Plain := [((9,32),(2,1)),((10,32),(2,1)),((11,32),(3,1)),((12,33),(2,1)),((13,32),(3,1)),((14,32),(3,1)),((15,32),(4,1))]
theorem part0_1 : opts0_1.flatMap (bucket 6 63 45 false 0 s0) = out0_1 := by decide +kernel
def opts0_2 : List (Nat × Nat) := [(16,1),(17,2),(18,2),(19,3),(20,2),(21,3),(22,3),(23,4)]
def out0_2 : Plain := [((17,4),(2,1)),((18,0),(2,1)),((19,0),(3,1)),((20,1),(2,1)),((21,0),(3,1)),((22,0),(3,1)),((23,0),(4,1))]
theorem part0_2 : opts0_2.flatMap (bucket 6 63 45 false 0 s0) = out0_2 := by decide +kernel
def opts0_3 : List (Nat × Nat) := [(24,2),(25,3),(26,3),(27,4),(28,3),(29,4),(30,4),(31,5)]
def out0_3 : Plain := [((25,0),(3,1)),((26,0),(3,1)),((27,0),(4,1)),((28,1),(3,1)),((29,0),(4,1)),((30,0),(4,1)),((31,0),(5,1))]
theorem part0_3 : opts0_3.flatMap (bucket 6 63 45 false 0 s0) = out0_3 := by decide +kernel
def opts0_4 : List (Nat × Nat) := [(32,1),(33,2),(34,2),(35,3),(36,2),(37,3),(38,3),(39,4)]
def out0_4 : Plain := [((33,12),(2,1)),((34,8),(2,1)),((35,8),(3,1)),((36,1),(2,1)),((37,0),(3,1)),((38,0),(3,1)),((39,0),(4,1))]
theorem part0_4 : opts0_4.flatMap (bucket 6 63 45 false 0 s0) = out0_4 := by decide +kernel
def opts0_5 : List (Nat × Nat) := [(40,2),(41,3),(42,3),(43,4),(44,3),(45,4),(46,4),(47,5)]
def out0_5 : Plain := [((41,0),(3,1)),((42,0),(3,1)),((43,0),(4,1)),((44,1),(3,1)),((45,0),(4,1)),((46,0),(4,1)),((47,0),(5,1))]
theorem part0_5 : opts0_5.flatMap (bucket 6 63 45 false 0 s0) = out0_5 := by decide +kernel
def opts0_6 : List (Nat × Nat) := [(48,2),(49,3),(50,3),(51,4),(52,3),(53,4),(54,4),(55,5)]
def out0_6 : Plain := [((49,4),(3,1)),((50,0),(3,1)),((51,0),(4,1)),((52,1),(3,1)),((53,0),(4,1)),((54,0),(4,1)),((55,0),(5,1))]
theorem part0_6 : opts0_6.flatMap (bucket 6 63 45 false 0 s0) = out0_6 := by decide +kernel
def opts0_7 : List (Nat × Nat) := [(56,3),(57,4),(58,4),(59,5),(60,4),(61,5),(62,5),(63,6)]
def out0_7 : Plain := [((57,0),(4,1)),((58,0),(4,1)),((59,0),(5,1)),((60,1),(4,1)),((61,0),(5,1)),((62,0),(5,1)),((63,0),(6,1))]
theorem part0_7 : opts0_7.flatMap (bucket 6 63 45 false 0 s0) = out0_7 := by decide +kernel
theorem opt0 : opts 6 63 false = opts0_0 ++ opts0_1 ++ opts0_2 ++ opts0_3 ++ opts0_4 ++ opts0_5 ++ opts0_6 ++ opts0_7 := by decide +kernel
theorem out_eq0 : out0_0 ++ out0_1 ++ out0_2 ++ out0_3 ++ out0_4 ++ out0_5 ++ out0_6 ++ out0_7 = s1 := by decide +kernel
theorem step0 : groupedStep 6 63 45 false 0 s0 = s1 := by
  unfold groupedStep
  rw [opt0]
  simp only [List.flatMap_append, part0_0, part0_1, part0_2, part0_3, part0_4, part0_5, part0_6, part0_7]
  exact out_eq0
#print axioms step0
end PerforatedGridProofStripCert2O

end
