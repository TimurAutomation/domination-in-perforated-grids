module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts19_0 : List (Nat × Nat) := [(0,0),(1,1),(4,1),(5,2),(8,1),(9,2),(12,2),(13,3)]
def out19_0 : Plain := [((0,0),(5,60)),((0,32),(4,28)),((0,8),(4,52)),((0,40),(4,68)),((0,4),(4,52)),((0,36),(3,20)),((0,12),(3,12)),((0,44),(3,40)),((0,1),(4,28)),((0,33),(3,8)),((0,9),(3,20)),((0,41),(3,8)),((0,5),(4,68)),((0,37),(3,8)),((0,13),(3,40)),((0,45),(4,2632)),((1,0),(5,28)),((1,32),(4,8)),((1,8),(4,20)),((1,40),(4,8)),((1,4),(5,656)),((1,36),(4,288)),((1,12),(4,64)),((1,44),(4,80)),((4,0),(4,32)),((4,32),(4,60)),((4,1),(4,80)),((4,33),(4,24)),((5,0),(5,292)),((5,32),(5,852)),((8,0),(4,32)),((8,32),(4,80)),((8,1),(4,60)),((8,33),(4,24)),((9,0),(5,124)),((9,32),(5,424)),((12,0),(5,52)),((12,32),(5,80)),((12,1),(5,80)),((12,33),(5,32)),((13,0),(6,508)),((13,32),(6,1140))]
theorem part19_0 : opts19_0.flatMap (bucket 6 45 63 false 0 s19) = out19_0 := by decide +kernel
def opts19_1 : List (Nat × Nat) := [(32,1),(33,2),(36,2),(37,3),(40,2),(41,3),(44,3),(45,4)]
def out19_1 : Plain := [((32,0),(5,28)),((32,8),(5,656)),((32,4),(4,20)),((32,12),(4,64)),((32,1),(4,8)),((32,9),(4,288)),((32,5),(4,8)),((32,13),(4,80)),((33,0),(5,8)),((33,8),(5,352)),((33,4),(5,352)),((33,12),(5,208)),((36,0),(5,124)),((36,1),(5,424)),((37,0),(6,1772)),((40,0),(5,292)),((40,1),(5,852)),((41,0),(6,1772)),((44,0),(6,508)),((44,1),(6,1140)),((45,0),(6,64))]
theorem part19_1 : opts19_1.flatMap (bucket 6 45 63 false 0 s19) = out19_1 := by decide +kernel
theorem opt19 : opts 6 45 false = opts19_0 ++ opts19_1 := by decide +kernel
theorem out_eq19 : out19_0 ++ out19_1 = s20 := by decide +kernel
theorem step19 : groupedStep 6 45 63 false 0 s19 = s20 := by
  unfold groupedStep
  rw [opt19]
  simp only [List.flatMap_append, part19_0, part19_1]
  exact out_eq19
#print axioms step19
end PerforatedGridProofStripCert2O

end
