module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts4_0 : List (Nat × Nat) := [(0,0),(1,1),(4,1),(5,2),(8,1),(9,2),(12,2),(13,3)]
def out4_0 : Plain := [((0,0),(5,28)),((0,32),(4,11)),((0,8),(4,24)),((0,40),(3,1)),((0,4),(4,24)),((0,36),(3,9)),((0,12),(3,8)),((0,44),(2,1)),((0,1),(4,11)),((0,33),(3,4)),((0,9),(3,9)),((0,41),(3,13)),((0,5),(3,1)),((0,37),(3,13)),((0,13),(2,1)),((0,45),(3,18)),((1,0),(5,15)),((1,32),(4,5)),((1,8),(4,12)),((1,40),(4,20)),((1,4),(4,4)),((1,36),(3,1)),((1,12),(3,1)),((1,44),(3,2)),((4,0),(4,14)),((4,32),(3,1)),((4,1),(3,1)),((4,33),(4,55)),((5,0),(4,3)),((5,32),(4,4)),((8,0),(4,14)),((8,32),(3,1)),((8,1),(3,1)),((8,33),(4,55)),((9,0),(4,1)),((9,32),(4,3)),((12,0),(5,20)),((12,32),(4,1)),((12,1),(4,1)),((12,33),(5,66)),((13,0),(5,3)),((13,32),(5,5))]
theorem part4_0 : opts4_0.flatMap (bucket 6 45 63 false 0 s4) = out4_0 := by decide +kernel
def opts4_1 : List (Nat × Nat) := [(32,1),(33,2),(36,2),(37,3),(40,2),(41,3),(44,3),(45,4)]
def out4_1 : Plain := [((32,0),(5,15)),((32,8),(4,4)),((32,4),(4,12)),((32,12),(3,1)),((32,1),(4,5)),((32,9),(3,1)),((32,5),(4,20)),((32,13),(3,2)),((33,0),(5,6)),((33,8),(4,1)),((33,4),(4,1)),((33,12),(4,4)),((36,0),(4,1)),((36,1),(4,3)),((37,0),(5,11)),((40,0),(4,3)),((40,1),(4,4)),((41,0),(5,11)),((44,0),(5,3)),((44,1),(5,5)),((45,0),(6,35))]
theorem part4_1 : opts4_1.flatMap (bucket 6 45 63 false 0 s4) = out4_1 := by decide +kernel
theorem opt4 : opts 6 45 false = opts4_0 ++ opts4_1 := by decide +kernel
theorem out_eq4 : out4_0 ++ out4_1 = s5 := by decide +kernel
theorem step4 : groupedStep 6 45 63 false 0 s4 = s5 := by
  unfold groupedStep
  rw [opt4]
  simp only [List.flatMap_append, part4_0, part4_1]
  exact out_eq4
#print axioms step4
end PerforatedGridProofStripCert2O

end
