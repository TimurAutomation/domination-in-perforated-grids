module

public import StripCert2OData

@[expose] public section

namespace PerforatedGridProofStripCert2O
open PerforatedGridProofStripBuckets PerforatedGridProofStripPrecompute PerforatedGridProofStripEnum PerforatedGridProofStripResults PerforatedGridProofGeometry
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def opts13_0 : List (Nat × Nat) := [(0,0),(1,1),(4,1),(5,2),(8,1),(9,2),(12,2),(13,3)]
def out13_0 : Plain := [((0,0),(5,60)),((0,32),(4,28)),((0,8),(4,52)),((0,40),(4,70)),((0,4),(4,52)),((0,36),(3,20)),((0,12),(3,12)),((0,44),(3,42)),((0,1),(4,28)),((0,33),(3,8)),((0,9),(3,20)),((0,41),(3,8)),((0,5),(4,70)),((0,37),(3,8)),((0,13),(3,42)),((0,45),(4,2588)),((1,0),(5,28)),((1,32),(4,8)),((1,8),(4,20)),((1,40),(4,8)),((1,4),(5,670)),((1,36),(4,298)),((1,12),(4,66)),((1,44),(4,84)),((4,0),(4,32)),((4,32),(4,62)),((4,1),(4,82)),((4,33),(4,24)),((5,0),(5,296)),((5,32),(5,846)),((8,0),(4,32)),((8,32),(4,82)),((8,1),(4,62)),((8,33),(4,24)),((9,0),(5,126)),((9,32),(5,438)),((12,0),(5,52)),((12,32),(5,82)),((12,1),(5,82)),((12,33),(5,32)),((13,0),(6,515)),((13,32),(6,1144))]
theorem part13_0 : opts13_0.flatMap (bucket 6 45 63 false 0 s13) = out13_0 := by decide +kernel
def opts13_1 : List (Nat × Nat) := [(32,1),(33,2),(36,2),(37,3),(40,2),(41,3),(44,3),(45,4)]
def out13_1 : Plain := [((32,0),(5,28)),((32,8),(5,670)),((32,4),(4,20)),((32,12),(4,66)),((32,1),(4,8)),((32,9),(4,298)),((32,5),(4,8)),((32,13),(4,84)),((33,0),(5,8)),((33,8),(5,362)),((33,4),(5,362)),((33,12),(5,216)),((36,0),(5,126)),((36,1),(5,438)),((37,0),(6,1784)),((40,0),(5,296)),((40,1),(5,846)),((41,0),(6,1784)),((44,0),(6,515)),((44,1),(6,1144)),((45,0),(6,64))]
theorem part13_1 : opts13_1.flatMap (bucket 6 45 63 false 0 s13) = out13_1 := by decide +kernel
theorem opt13 : opts 6 45 false = opts13_0 ++ opts13_1 := by decide +kernel
theorem out_eq13 : out13_0 ++ out13_1 = s14 := by decide +kernel
theorem step13 : groupedStep 6 45 63 false 0 s13 = s14 := by
  unfold groupedStep
  rw [opt13]
  simp only [List.flatMap_append, part13_0, part13_1]
  exact out_eq13
#print axioms step13
end PerforatedGridProofStripCert2O

end
