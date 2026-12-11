module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts16_0 : List (Nat × Nat) := [(0,0),(1,1),(4,1),(5,2),(8,1),(9,2),(12,2),(13,3)]
def out16_0 : Plain := [((0,0),(5,60)),((0,32),(4,28)),((0,8),(4,52)),((0,40),(4,68)),((0,4),(4,52)),((0,36),(3,20)),((0,12),(3,12)),((0,44),(3,40)),((0,1),(4,28)),((0,33),(3,8)),((0,9),(3,20)),((0,41),(3,8)),((0,5),(4,68)),((0,37),(3,8)),((0,13),(3,40)),((0,45),(4,2668)),((1,0),(5,28)),((1,32),(4,8)),((1,8),(4,20)),((1,40),(4,8)),((1,4),(5,660)),((1,36),(4,292)),((1,12),(4,64)),((1,44),(4,80)),((4,0),(4,32)),((4,32),(4,60)),((4,1),(4,80)),((4,33),(4,24)),((5,0),(5,292)),((5,32),(5,862)),((8,0),(4,32)),((8,32),(4,80)),((8,1),(4,60)),((8,33),(4,24)),((9,0),(5,124)),((9,32),(5,428)),((12,0),(5,52)),((12,32),(5,80)),((12,1),(5,80)),((12,33),(5,32)),((13,0),(6,510)),((13,32),(6,1154))]
theorem part16_0 : opts16_0.flatMap (bucket 6 45 63 false 0 s16) = out16_0 := by decide +kernel
def opts16_1 : List (Nat × Nat) := [(32,1),(33,2),(36,2),(37,3),(40,2),(41,3),(44,3),(45,4)]
def out16_1 : Plain := [((32,0),(5,28)),((32,8),(5,660)),((32,4),(4,20)),((32,12),(4,64)),((32,1),(4,8)),((32,9),(4,292)),((32,5),(4,8)),((32,13),(4,80)),((33,0),(5,8)),((33,8),(5,356)),((33,4),(5,356)),((33,12),(5,208)),((36,0),(5,124)),((36,1),(5,428)),((37,0),(6,1786)),((40,0),(5,292)),((40,1),(5,862)),((41,0),(6,1786)),((44,0),(6,510)),((44,1),(6,1154)),((45,0),(6,64))]
theorem part16_1 : opts16_1.flatMap (bucket 6 45 63 false 0 s16) = out16_1 := by decide +kernel
theorem opt16 : opts 6 45 false = opts16_0 ++ opts16_1 := by decide +kernel
theorem out_eq16 : out16_0 ++ out16_1 = s17 := by decide +kernel
theorem step16 : groupedStep 6 45 63 false 0 s16 = s17 := by
  unfold groupedStep
  rw [opt16]
  simp only [List.flatMap_append, part16_0, part16_1]
  exact out_eq16
#print axioms step16
end PerforatedGridProofStripCert2O

end
