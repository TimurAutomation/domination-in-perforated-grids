module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts1_0 : List (Nat × Nat) := [(0,0),(1,1),(4,1),(5,2),(8,1),(9,2),(12,2),(13,3)]
def out1_0 : Plain := [((0,0),(4,1)),((0,32),(4,1)),((0,8),(3,1)),((0,40),(3,1)),((0,4),(3,1)),((0,36),(3,1)),((0,12),(4,1)),((0,44),(3,1)),((0,1),(4,1)),((0,33),(4,1)),((0,9),(3,1)),((0,41),(3,1)),((0,5),(3,1)),((0,37),(3,1)),((0,13),(3,1)),((0,45),(2,1)),((1,0),(4,1)),((1,32),(4,1)),((1,8),(3,1)),((1,40),(3,1)),((1,4),(4,2)),((1,36),(4,2)),((1,12),(4,1)),((1,44),(3,1)),((4,0),(4,3)),((4,32),(3,1)),((4,1),(4,3)),((4,33),(3,1)),((5,0),(4,1)),((5,32),(4,3)),((8,0),(4,3)),((8,32),(4,3)),((8,1),(3,1)),((8,33),(3,1)),((9,0),(4,2)),((9,32),(4,2)),((12,0),(4,1)),((12,32),(4,1)),((12,1),(4,1)),((12,33),(4,1)),((13,0),(5,3)),((13,32),(5,3))]
theorem part1_0 : opts1_0.flatMap (bucket 6 45 63 false 0 s1) = out1_0 := by decide +kernel
def opts1_1 : List (Nat × Nat) := [(32,1),(33,2),(36,2),(37,3),(40,2),(41,3),(44,3),(45,4)]
def out1_1 : Plain := [((32,0),(4,1)),((32,8),(4,2)),((32,4),(3,1)),((32,12),(4,1)),((32,1),(4,1)),((32,9),(4,2)),((32,5),(3,1)),((32,13),(3,1)),((33,0),(4,1)),((33,8),(4,2)),((33,4),(4,2)),((33,12),(4,1)),((36,0),(4,2)),((36,1),(4,2)),((37,0),(5,7)),((40,0),(4,1)),((40,1),(4,3)),((41,0),(5,7)),((44,0),(5,3)),((44,1),(5,3)),((45,0),(6,9))]
theorem part1_1 : opts1_1.flatMap (bucket 6 45 63 false 0 s1) = out1_1 := by decide +kernel
theorem opt1 : opts 6 45 false = opts1_0 ++ opts1_1 := by decide +kernel
theorem out_eq1 : out1_0 ++ out1_1 = s2 := by decide +kernel
theorem step1 : groupedStep 6 45 63 false 0 s1 = s2 := by
  unfold groupedStep
  rw [opt1]
  simp only [List.flatMap_append, part1_0, part1_1]
  exact out_eq1
#print axioms step1
end PerforatedGridProofStripCert2O

end
