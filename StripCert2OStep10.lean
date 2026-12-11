module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts10_0 : List (Nat × Nat) := [(0,0),(1,1),(4,1),(5,2),(8,1),(9,2),(12,2),(13,3)]
def out10_0 : Plain := [((0,0),(5,60)),((0,32),(4,28)),((0,8),(4,52)),((0,40),(4,79)),((0,4),(4,52)),((0,36),(3,20)),((0,12),(3,12)),((0,44),(3,43)),((0,1),(4,28)),((0,33),(3,8)),((0,9),(3,20)),((0,41),(3,16)),((0,5),(4,79)),((0,37),(3,16)),((0,13),(3,43)),((0,45),(3,8)),((1,0),(5,30)),((1,32),(4,10)),((1,8),(4,22)),((1,40),(4,22)),((1,4),(5,586)),((1,36),(4,267)),((1,12),(4,67)),((1,44),(4,94)),((4,0),(4,32)),((4,32),(4,65)),((4,1),(4,83)),((4,33),(4,56)),((5,0),(5,269)),((5,32),(5,755)),((8,0),(4,32)),((8,32),(4,83)),((8,1),(4,65)),((8,33),(4,56)),((9,0),(5,131)),((9,32),(5,441)),((12,0),(5,52)),((12,32),(5,85)),((12,1),(5,85)),((12,33),(5,72)),((13,0),(6,448)),((13,32),(6,1022))]
theorem part10_0 : opts10_0.flatMap (bucket 6 45 63 false 0 s10) = out10_0 := by decide +kernel
def opts10_1 : List (Nat × Nat) := [(32,1),(33,2),(36,2),(37,3),(40,2),(41,3),(44,3),(45,4)]
def out10_1 : Plain := [((32,0),(5,30)),((32,8),(5,586)),((32,4),(4,22)),((32,12),(4,67)),((32,1),(4,10)),((32,9),(4,267)),((32,5),(4,22)),((32,13),(4,94)),((33,0),(5,12)),((33,8),(5,327)),((33,4),(5,327)),((33,12),(5,228)),((36,0),(5,131)),((36,1),(5,441)),((37,0),(6,1592)),((40,0),(5,269)),((40,1),(5,755)),((41,0),(6,1592)),((44,0),(6,448)),((44,1),(6,1022)),((45,0),(6,48))]
theorem part10_1 : opts10_1.flatMap (bucket 6 45 63 false 0 s10) = out10_1 := by decide +kernel
theorem opt10 : opts 6 45 false = opts10_0 ++ opts10_1 := by decide +kernel
theorem out_eq10 : out10_0 ++ out10_1 = s11 := by decide +kernel
theorem step10 : groupedStep 6 45 63 false 0 s10 = s11 := by
  unfold groupedStep
  rw [opt10]
  simp only [List.flatMap_append, part10_0, part10_1]
  exact out_eq10
#print axioms step10
end PerforatedGridProofStripCert2O

end
