module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts7_0 : List (Nat × Nat) := [(0,0),(1,1),(4,1),(5,2),(8,1),(9,2),(12,2),(13,3)]
def out7_0 : Plain := [((0,0),(5,52)),((0,32),(4,25)),((0,8),(4,43)),((0,40),(4,76)),((0,4),(4,43)),((0,36),(3,18)),((0,12),(3,12)),((0,44),(3,32)),((0,1),(4,25)),((0,33),(3,8)),((0,9),(3,18)),((0,41),(3,20)),((0,5),(4,76)),((0,37),(3,20)),((0,13),(3,32)),((0,45),(3,12)),((1,0),(5,29)),((1,32),(4,11)),((1,8),(4,21)),((1,40),(4,29)),((1,4),(4,2)),((1,36),(3,2)),((1,12),(4,55)),((1,44),(4,76)),((4,0),(4,24)),((4,32),(4,56)),((4,1),(4,63)),((4,33),(4,72)),((5,0),(5,202)),((5,32),(4,6)),((8,0),(4,24)),((8,32),(4,63)),((8,1),(4,56)),((8,33),(4,72)),((9,0),(5,108)),((9,32),(4,2)),((12,0),(5,38)),((12,32),(5,73)),((12,1),(5,73)),((12,33),(5,92)),((13,0),(5,1)),((13,32),(5,8))]
theorem part7_0 : opts7_0.flatMap (bucket 6 45 63 false 0 s7) = out7_0 := by decide +kernel
def opts7_1 : List (Nat × Nat) := [(32,1),(33,2),(36,2),(37,3),(40,2),(41,3),(44,3),(45,4)]
def out7_1 : Plain := [((32,0),(5,29)),((32,8),(4,2)),((32,4),(4,21)),((32,12),(4,55)),((32,1),(4,11)),((32,9),(3,2)),((32,5),(4,29)),((32,13),(4,76)),((33,0),(5,14)),((33,8),(4,2)),((33,4),(4,2)),((33,12),(5,184)),((36,0),(5,108)),((36,1),(4,2)),((37,0),(5,8)),((40,0),(5,202)),((40,1),(4,6)),((41,0),(5,8)),((44,0),(5,1)),((44,1),(5,8)),((45,0),(6,54))]
theorem part7_1 : opts7_1.flatMap (bucket 6 45 63 false 0 s7) = out7_1 := by decide +kernel
theorem opt7 : opts 6 45 false = opts7_0 ++ opts7_1 := by decide +kernel
theorem out_eq7 : out7_0 ++ out7_1 = s8 := by decide +kernel
theorem step7 : groupedStep 6 45 63 false 0 s7 = s8 := by
  unfold groupedStep
  rw [opt7]
  simp only [List.flatMap_append, part7_0, part7_1]
  exact out_eq7
#print axioms step7
end PerforatedGridProofStripCert2O

end
