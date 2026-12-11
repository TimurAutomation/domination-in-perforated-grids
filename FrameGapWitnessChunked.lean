module

public import FrameADDBase

@[expose] public section

namespace PerforatedGridProofFrameGap
open PerforatedGridProofGeometry PerforatedGridProofGeneral
set_option maxHeartbeats 18000000
set_option maxRecDepth 32768
def H : Finset Cell := {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,2),(1,7),(2,0),(2,2),(2,4),(2,7),(3,0),(3,2),(3,3),(3,4),(3,5),(3,7),(4,0),(4,3),(4,4),(4,7),(5,0),(5,7),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7)}
def ordinary : Finset Cell := {(0,2),(0,5),(0,8),(0,11),(0,14),(0,17),(0,20),(0,23),(1,0),(2,3),(2,6),(2,9),(2,12),(2,15),(2,18),(2,21),(3,1),(3,8),(3,23),(4,2),(5,0),(5,6),(5,21),(6,2),(6,8),(6,12),(6,13),(6,23),(8,0),(8,6),(8,14),(8,21),(9,2),(9,8),(9,11),(9,12),(9,17),(9,23),(10,15),(11,0),(11,6),(11,9),(11,13),(11,16),(11,21),(12,2),(12,11),(12,23),(13,14),(14,0),(14,9),(14,12),(14,21),(15,2),(15,23),(17,0),(17,21),(18,2),(18,5),(18,8),(18,11),(18,14),(18,17),(18,19),(18,23),(19,20),(20,0),(20,3),(20,6),(20,9),(20,12),(20,15),(20,18),(20,22)}
def indep : Finset Cell := {(0,0),(0,2),(0,5),(0,8),(0,11),(0,14),(0,17),(0,20),(0,23),(2,0),(2,3),(2,6),(2,9),(2,12),(2,15),(2,18),(2,21),(3,2),(3,8),(3,23),(5,0),(5,6),(5,21),(6,2),(6,8),(6,12),(6,14),(6,23),(8,0),(8,6),(8,12),(8,21),(9,2),(9,8),(9,11),(9,14),(9,17),(9,23),(11,0),(11,6),(11,9),(11,12),(11,15),(11,17),(11,21),(12,2),(12,10),(12,14),(12,23),(13,11),(14,0),(14,9),(14,13),(14,21),(15,2),(15,23),(17,0),(17,21),(18,2),(18,5),(18,8),(18,11),(18,14),(18,17),(18,20),(18,23),(20,0),(20,3),(20,6),(20,9),(20,12),(20,15),(20,18),(20,21),(20,23)}
theorem frame : Frame H 7 8 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro x y hm
    simp [H] at hm
    omega
  · intro x y hx hx' hy hy' border
    have xs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
    have ys : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 := by omega
    rcases xs with h|h|h|h|h|h|h <;> subst x <;>
      rcases ys with h|h|h|h|h|h|h|h <;> subst y <;> simp_all [H]
theorem vertices : (block H).card=280 := by
  rw [block_card]
  decide +kernel

open PerforatedGridProofDecisionElim
theorem hEq : H=PerforatedGridProofFrameADD.H := by decide +kernel
theorem vEq : PerforatedGridProofFrameADD.vs.toFinset=block H := by rw [hEq]; exact PerforatedGridProofFrameADD.graphEq
theorem joinAll {α : Type} (P : α→Prop) (xs ys : List α)
    (a : ∀ p∈xs,P p) (b : ∀ p∈ys,P p) :
    ∀ p∈xs++ys,P p := by
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · exact a p h
  · exact b p h
def pairOK (D : Finset Cell) (p : Cell×Cell) : Prop := p.2∈D ∧ hit p.1 p.2
theorem pairCover (D : Finset Cell) (ps : List (Cell×Cell))
    (eq : ps.map Prod.fst=PerforatedGridProofFrameADD.vs) (ok : ∀ p∈ps,pairOK D p) :
    dominatesMask H D := by
  intro p hp
  rw [←vEq,←eq,List.mem_toFinset] at hp
  obtain ⟨pq,hpq,he⟩:=List.mem_map.mp hp
  obtain ⟨hq,hh⟩:=ok pq hpq
  exact ⟨pq.2,hq,by rw [←he]; exact hh⟩
def ordinaryList0 : List Cell := [(0,2),(0,5),(0,8),(0,11),(0,14),(0,17),(0,20),(0,23),(1,0),(2,3)]
theorem ordinaryList0OK : ∀ p∈ordinaryList0,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList1 : List Cell := [(2,6),(2,9),(2,12),(2,15),(2,18),(2,21),(3,1),(3,8),(3,23),(4,2)]
theorem ordinaryList1OK : ∀ p∈ordinaryList1,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList2 : List Cell := [(5,0),(5,6),(5,21),(6,2),(6,8),(6,12),(6,13),(6,23),(8,0),(8,6)]
theorem ordinaryList2OK : ∀ p∈ordinaryList2,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList3 : List Cell := [(8,14),(8,21),(9,2),(9,8),(9,11),(9,12),(9,17),(9,23),(10,15),(11,0)]
theorem ordinaryList3OK : ∀ p∈ordinaryList3,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList4 : List Cell := [(11,6),(11,9),(11,13),(11,16),(11,21),(12,2),(12,11),(12,23),(13,14),(14,0)]
theorem ordinaryList4OK : ∀ p∈ordinaryList4,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList5 : List Cell := [(14,9),(14,12),(14,21),(15,2),(15,23),(17,0),(17,21),(18,2),(18,5),(18,8)]
theorem ordinaryList5OK : ∀ p∈ordinaryList5,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList6 : List Cell := [(18,11),(18,14),(18,17),(18,19),(18,23),(19,20),(20,0),(20,3),(20,6),(20,9)]
theorem ordinaryList6OK : ∀ p∈ordinaryList6,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList7 : List Cell := [(20,12),(20,15),(20,18),(20,22)]
theorem ordinaryList7OK : ∀ p∈ordinaryList7,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def ordinaryList : List Cell := ordinaryList0 ++ ordinaryList1 ++ ordinaryList2 ++ ordinaryList3 ++ ordinaryList4 ++ ordinaryList5 ++ ordinaryList6 ++ ordinaryList7
theorem ordinaryListOK : ∀ p∈ordinaryList,p∈PerforatedGridProofFrameADD.vs := by unfold ordinaryList; exact (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ ordinaryList0OK ordinaryList1OK) ordinaryList2OK) ordinaryList3OK) ordinaryList4OK) ordinaryList5OK) ordinaryList6OK) ordinaryList7OK)
theorem ordinaryEq : ordinaryList.toFinset=ordinary := by decide +kernel
theorem ordinarySubset : ordinary⊆block H := by
  intro p hp
  rw [←ordinaryEq,List.mem_toFinset] at hp
  rw [←vEq,List.mem_toFinset]
  exact ordinaryListOK p hp
def ordinaryPairs0 : List (Cell × Cell) := [((0,0),(1,0)),((0,23),(0,23)),((6,12),(6,12)),((6,13),(6,12)),((6,14),(6,13)),((7,12),(6,12)),((7,14),(8,14)),((8,13),(8,14)),((9,17),(9,17)),((10,17),(9,17))]
theorem ordinaryPairs0OK : ∀ p∈ordinaryPairs0,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs1 : List (Cell × Cell) := [((11,17),(11,16)),((9,16),(9,17)),((11,16),(11,16)),((10,15),(10,15)),((11,6),(11,6)),((14,9),(14,9)),((14,14),(13,14)),((20,0),(20,0)),((20,23),(20,22)),((0,1),(0,2))]
theorem ordinaryPairs1OK : ∀ p∈ordinaryPairs1,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs2 : List (Cell × Cell) := [((0,22),(0,23)),((10,6),(11,6)),((13,9),(14,9)),((13,14),(13,14)),((19,0),(20,0)),((19,23),(18,23)),((8,12),(9,12)),((9,15),(10,15)),((1,0),(1,0)),((1,23),(0,23))]
theorem ordinaryPairs2OK : ∀ p∈ordinaryPairs2,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs3 : List (Cell × Cell) := [((11,7),(11,6)),((14,10),(14,9)),((14,13),(14,12)),((20,1),(20,0)),((20,22),(20,22)),((10,14),(10,15)),((11,15),(10,15)),((0,4),(0,5)),((2,4),(2,3)),((0,7),(0,8))]
theorem ordinaryPairs3OK : ∀ p∈ordinaryPairs3,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs4 : List (Cell × Cell) := [((0,10),(0,11)),((2,10),(2,9)),((0,13),(0,14)),((2,13),(2,12)),((0,16),(0,17)),((2,16),(2,15)),((0,19),(0,20)),((2,19),(2,18)),((4,0),(5,0)),((4,2),(4,2))]
theorem ordinaryPairs4OK : ∀ p∈ordinaryPairs4,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs5 : List (Cell × Cell) := [((4,6),(5,6)),((4,8),(3,8)),((4,21),(5,21)),((4,23),(3,23)),((7,0),(8,0)),((7,2),(6,2)),((7,6),(8,6)),((7,8),(6,8)),((7,21),(8,21)),((7,23),(6,23))]
theorem ordinaryPairs5OK : ∀ p∈ordinaryPairs5,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs6 : List (Cell × Cell) := [((9,10),(9,11)),((10,0),(11,0)),((10,2),(9,2)),((10,21),(11,21)),((10,23),(9,23)),((13,0),(14,0)),((13,2),(12,2)),((13,21),(14,21)),((13,23),(12,23)),((16,0),(17,0))]
theorem ordinaryPairs6OK : ∀ p∈ordinaryPairs6,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs7 : List (Cell × Cell) := [((16,2),(15,2)),((16,21),(17,21)),((16,23),(15,23)),((18,4),(18,5)),((20,4),(20,3)),((18,7),(18,8)),((20,7),(20,6)),((18,10),(18,11)),((20,10),(20,9)),((18,13),(18,14))]
theorem ordinaryPairs7OK : ∀ p∈ordinaryPairs7,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs8 : List (Cell × Cell) := [((20,13),(20,12)),((18,16),(18,17)),((20,16),(20,15)),((18,19),(18,19)),((20,19),(20,18)),((8,14),(8,14)),((9,13),(9,12)),((9,14),(8,14)),((1,2),(0,2)),((2,1),(3,1))]
theorem ordinaryPairs8OK : ∀ p∈ordinaryPairs8,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs9 : List (Cell × Cell) := [((1,21),(2,21)),((2,22),(2,21)),((9,7),(9,8)),((10,8),(9,8)),((10,12),(9,12)),((11,13),(11,13)),((13,12),(14,12)),((12,10),(12,11)),((11,14),(11,13)),((12,13),(11,13))]
theorem ordinaryPairs9OK : ∀ p∈ordinaryPairs9,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs10 : List (Cell × Cell) := [((12,14),(13,14)),((11,12),(11,13)),((11,11),(12,11)),((12,11),(12,11)),((12,12),(12,11)),((13,11),(12,11)),((14,11),(14,12)),((14,12),(14,12)),((11,10),(11,9)),((12,9),(11,9))]
theorem ordinaryPairs10OK : ∀ p∈ordinaryPairs10,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs11 : List (Cell × Cell) := [((9,11),(9,11)),((9,12),(9,11)),((10,11),(9,11)),((9,9),(9,8)),((10,9),(11,9)),((11,8),(11,9)),((11,9),(11,9)),((8,6),(8,6)),((9,6),(8,6)),((8,7),(8,6))]
theorem ordinaryPairs11OK : ∀ p∈ordinaryPairs11,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs12 : List (Cell × Cell) := [((8,8),(9,8)),((9,8),(9,8)),((6,7),(6,8)),((5,6),(5,6)),((6,6),(5,6)),((5,7),(5,6)),((5,8),(6,8)),((6,8),(6,8)),((3,7),(3,8)),((3,6),(2,6))]
theorem ordinaryPairs12OK : ∀ p∈ordinaryPairs12,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs13 : List (Cell × Cell) := [((2,7),(2,6)),((3,8),(3,8)),((18,1),(18,2)),((19,2),(18,2)),((18,22),(18,23)),((19,21),(19,20)),((1,5),(0,5)),((1,8),(0,8)),((1,11),(0,11)),((1,14),(0,14))]
theorem ordinaryPairs13OK : ∀ p∈ordinaryPairs13,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs14 : List (Cell × Cell) := [((1,17),(0,17)),((5,1),(5,0)),((5,22),(5,21)),((8,1),(8,0)),((8,22),(8,21)),((11,1),(11,0)),((11,22),(11,21)),((14,1),(14,0)),((14,22),(14,21)),((19,5),(18,5))]
theorem ordinaryPairs14OK : ∀ p∈ordinaryPairs14,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs15 : List (Cell × Cell) := [((19,8),(18,8)),((19,11),(18,11)),((19,14),(18,14)),((19,17),(18,17)),((0,20),(0,20)),((0,21),(0,20)),((1,20),(0,20)),((2,20),(2,21)),((17,0),(17,0)),((18,0),(17,0))]
theorem ordinaryPairs15OK : ∀ p∈ordinaryPairs15,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs16 : List (Cell × Cell) := [((17,1),(17,0)),((17,2),(18,2)),((17,21),(17,21)),((17,22),(17,21)),((17,23),(18,23)),((18,23),(18,23)),((18,17),(18,17)),((18,18),(18,17)),((19,18),(20,18)),((20,17),(20,18))]
theorem ordinaryPairs16OK : ∀ p∈ordinaryPairs16,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs17 : List (Cell × Cell) := [((20,18),(20,18)),((0,2),(0,2)),((0,3),(0,2)),((1,3),(2,3)),((2,3),(2,3)),((0,5),(0,5)),((0,6),(0,5)),((1,6),(2,6)),((2,5),(2,6)),((2,6),(2,6))]
theorem ordinaryPairs17OK : ∀ p∈ordinaryPairs17,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs18 : List (Cell × Cell) := [((0,8),(0,8)),((0,9),(0,8)),((1,9),(2,9)),((2,8),(2,9)),((2,9),(2,9)),((0,11),(0,11)),((0,12),(0,11)),((1,12),(2,12)),((2,11),(2,12)),((2,12),(2,12))]
theorem ordinaryPairs18OK : ∀ p∈ordinaryPairs18,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs19 : List (Cell × Cell) := [((0,14),(0,14)),((0,15),(0,14)),((1,15),(2,15)),((2,14),(2,15)),((2,15),(2,15)),((0,17),(0,17)),((0,18),(0,17)),((1,18),(2,18)),((2,17),(2,18)),((2,18),(2,18))]
theorem ordinaryPairs19OK : ∀ p∈ordinaryPairs19,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs20 : List (Cell × Cell) := [((2,0),(1,0)),((2,2),(2,3)),((3,0),(3,1)),((3,1),(3,1)),((3,2),(3,1)),((2,21),(2,21)),((2,23),(3,23)),((3,21),(2,21)),((3,22),(3,23)),((3,23),(3,23))]
theorem ordinaryPairs20OK : ∀ p∈ordinaryPairs20,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs21 : List (Cell × Cell) := [((5,0),(5,0)),((5,2),(4,2)),((6,0),(5,0)),((6,1),(6,2)),((6,2),(6,2)),((5,21),(5,21)),((5,23),(6,23)),((6,21),(5,21)),((6,22),(6,23)),((6,23),(6,23))]
theorem ordinaryPairs21OK : ∀ p∈ordinaryPairs21,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs22 : List (Cell × Cell) := [((8,0),(8,0)),((8,2),(9,2)),((9,0),(8,0)),((9,1),(9,2)),((9,2),(9,2)),((8,21),(8,21)),((8,23),(9,23)),((9,21),(8,21)),((9,22),(9,23)),((9,23),(9,23))]
theorem ordinaryPairs22OK : ∀ p∈ordinaryPairs22,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs23 : List (Cell × Cell) := [((11,0),(11,0)),((11,2),(12,2)),((12,0),(11,0)),((12,1),(12,2)),((12,2),(12,2)),((11,21),(11,21)),((11,23),(12,23)),((12,21),(11,21)),((12,22),(12,23)),((12,23),(12,23))]
theorem ordinaryPairs23OK : ∀ p∈ordinaryPairs23,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs24 : List (Cell × Cell) := [((14,0),(14,0)),((14,2),(15,2)),((15,0),(14,0)),((15,1),(15,2)),((15,2),(15,2)),((14,21),(14,21)),((14,23),(15,23)),((15,21),(14,21)),((15,22),(15,23)),((15,23),(15,23))]
theorem ordinaryPairs24OK : ∀ p∈ordinaryPairs24,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs25 : List (Cell × Cell) := [((18,2),(18,2)),((18,3),(18,2)),((19,3),(20,3)),((20,2),(20,3)),((20,3),(20,3)),((18,5),(18,5)),((18,6),(18,5)),((19,6),(20,6)),((20,5),(20,6)),((20,6),(20,6))]
theorem ordinaryPairs25OK : ∀ p∈ordinaryPairs25,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs26 : List (Cell × Cell) := [((18,8),(18,8)),((18,9),(18,8)),((19,9),(20,9)),((20,8),(20,9)),((20,9),(20,9)),((18,11),(18,11)),((18,12),(18,11)),((18,14),(18,14)),((18,15),(18,14)),((18,20),(18,19))]
theorem ordinaryPairs26OK : ∀ p∈ordinaryPairs26,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs27 : List (Cell × Cell) := [((18,21),(17,21)),((19,12),(20,12)),((19,15),(20,15)),((19,20),(19,20)),((20,11),(20,12)),((20,12),(20,12)),((20,14),(20,15)),((20,15),(20,15)),((20,20),(19,20)),((20,21),(20,22))]
theorem ordinaryPairs27OK : ∀ p∈ordinaryPairs27,pairOK ordinary p := by unfold pairOK hit adjacent; decide +kernel
def ordinaryPairs : List (Cell × Cell) := ordinaryPairs0 ++ ordinaryPairs1 ++ ordinaryPairs2 ++ ordinaryPairs3 ++ ordinaryPairs4 ++ ordinaryPairs5 ++ ordinaryPairs6 ++ ordinaryPairs7 ++ ordinaryPairs8 ++ ordinaryPairs9 ++ ordinaryPairs10 ++ ordinaryPairs11 ++ ordinaryPairs12 ++ ordinaryPairs13 ++ ordinaryPairs14 ++ ordinaryPairs15 ++ ordinaryPairs16 ++ ordinaryPairs17 ++ ordinaryPairs18 ++ ordinaryPairs19 ++ ordinaryPairs20 ++ ordinaryPairs21 ++ ordinaryPairs22 ++ ordinaryPairs23 ++ ordinaryPairs24 ++ ordinaryPairs25 ++ ordinaryPairs26 ++ ordinaryPairs27
theorem ordinaryPairsOK : ∀ p∈ordinaryPairs,pairOK ordinary p := by unfold ordinaryPairs; exact (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ ordinaryPairs0OK ordinaryPairs1OK) ordinaryPairs2OK) ordinaryPairs3OK) ordinaryPairs4OK) ordinaryPairs5OK) ordinaryPairs6OK) ordinaryPairs7OK) ordinaryPairs8OK) ordinaryPairs9OK) ordinaryPairs10OK) ordinaryPairs11OK) ordinaryPairs12OK) ordinaryPairs13OK) ordinaryPairs14OK) ordinaryPairs15OK) ordinaryPairs16OK) ordinaryPairs17OK) ordinaryPairs18OK) ordinaryPairs19OK) ordinaryPairs20OK) ordinaryPairs21OK) ordinaryPairs22OK) ordinaryPairs23OK) ordinaryPairs24OK) ordinaryPairs25OK) ordinaryPairs26OK) ordinaryPairs27OK)
theorem ordinaryDom : dominatesMask H ordinary := pairCover ordinary ordinaryPairs (by decide +kernel) ordinaryPairsOK
def indepList0 : List Cell := [(0,0),(0,2),(0,5),(0,8),(0,11),(0,14),(0,17),(0,20),(0,23),(2,0)]
theorem indepList0OK : ∀ p∈indepList0,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList1 : List Cell := [(2,3),(2,6),(2,9),(2,12),(2,15),(2,18),(2,21),(3,2),(3,8),(3,23)]
theorem indepList1OK : ∀ p∈indepList1,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList2 : List Cell := [(5,0),(5,6),(5,21),(6,2),(6,8),(6,12),(6,14),(6,23),(8,0),(8,6)]
theorem indepList2OK : ∀ p∈indepList2,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList3 : List Cell := [(8,12),(8,21),(9,2),(9,8),(9,11),(9,14),(9,17),(9,23),(11,0),(11,6)]
theorem indepList3OK : ∀ p∈indepList3,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList4 : List Cell := [(11,9),(11,12),(11,15),(11,17),(11,21),(12,2),(12,10),(12,14),(12,23),(13,11)]
theorem indepList4OK : ∀ p∈indepList4,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList5 : List Cell := [(14,0),(14,9),(14,13),(14,21),(15,2),(15,23),(17,0),(17,21),(18,2),(18,5)]
theorem indepList5OK : ∀ p∈indepList5,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList6 : List Cell := [(18,8),(18,11),(18,14),(18,17),(18,20),(18,23),(20,0),(20,3),(20,6),(20,9)]
theorem indepList6OK : ∀ p∈indepList6,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList7 : List Cell := [(20,12),(20,15),(20,18),(20,21),(20,23)]
theorem indepList7OK : ∀ p∈indepList7,p∈PerforatedGridProofFrameADD.vs := by decide +kernel
def indepList : List Cell := indepList0 ++ indepList1 ++ indepList2 ++ indepList3 ++ indepList4 ++ indepList5 ++ indepList6 ++ indepList7
theorem indepListOK : ∀ p∈indepList,p∈PerforatedGridProofFrameADD.vs := by unfold indepList; exact (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ indepList0OK indepList1OK) indepList2OK) indepList3OK) indepList4OK) indepList5OK) indepList6OK) indepList7OK)
theorem indepEq : indepList.toFinset=indep := by decide +kernel
theorem indepSubset : indep⊆block H := by
  intro p hp
  rw [←indepEq,List.mem_toFinset] at hp
  rw [←vEq,List.mem_toFinset]
  exact indepListOK p hp
def indepPairs0 : List (Cell × Cell) := [((0,0),(0,0)),((0,23),(0,23)),((6,12),(6,12)),((6,13),(6,12)),((6,14),(6,14)),((7,12),(6,12)),((7,14),(6,14)),((8,13),(8,12)),((9,17),(9,17)),((10,17),(9,17))]
theorem indepPairs0OK : ∀ p∈indepPairs0,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs1 : List (Cell × Cell) := [((11,17),(11,17)),((9,16),(9,17)),((11,16),(11,15)),((10,15),(11,15)),((11,6),(11,6)),((14,9),(14,9)),((14,14),(14,13)),((20,0),(20,0)),((20,23),(20,23)),((0,1),(0,0))]
theorem indepPairs1OK : ∀ p∈indepPairs1,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs2 : List (Cell × Cell) := [((0,22),(0,23)),((10,6),(11,6)),((13,9),(14,9)),((13,14),(12,14)),((19,0),(20,0)),((19,23),(18,23)),((8,12),(8,12)),((9,15),(9,14)),((1,0),(0,0)),((1,23),(0,23))]
theorem indepPairs2OK : ∀ p∈indepPairs2,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs3 : List (Cell × Cell) := [((11,7),(11,6)),((14,10),(14,9)),((14,13),(14,13)),((20,1),(20,0)),((20,22),(20,21)),((10,14),(9,14)),((11,15),(11,15)),((0,4),(0,5)),((2,4),(2,3)),((0,7),(0,8))]
theorem indepPairs3OK : ∀ p∈indepPairs3,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs4 : List (Cell × Cell) := [((0,10),(0,11)),((2,10),(2,9)),((0,13),(0,14)),((2,13),(2,12)),((0,16),(0,17)),((2,16),(2,15)),((0,19),(0,20)),((2,19),(2,18)),((4,0),(5,0)),((4,2),(3,2))]
theorem indepPairs4OK : ∀ p∈indepPairs4,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs5 : List (Cell × Cell) := [((4,6),(5,6)),((4,8),(3,8)),((4,21),(5,21)),((4,23),(3,23)),((7,0),(8,0)),((7,2),(6,2)),((7,6),(8,6)),((7,8),(6,8)),((7,21),(8,21)),((7,23),(6,23))]
theorem indepPairs5OK : ∀ p∈indepPairs5,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs6 : List (Cell × Cell) := [((9,10),(9,11)),((10,0),(11,0)),((10,2),(9,2)),((10,21),(11,21)),((10,23),(9,23)),((13,0),(14,0)),((13,2),(12,2)),((13,21),(14,21)),((13,23),(12,23)),((16,0),(17,0))]
theorem indepPairs6OK : ∀ p∈indepPairs6,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs7 : List (Cell × Cell) := [((16,2),(15,2)),((16,21),(17,21)),((16,23),(15,23)),((18,4),(18,5)),((20,4),(20,3)),((18,7),(18,8)),((20,7),(20,6)),((18,10),(18,11)),((20,10),(20,9)),((18,13),(18,14))]
theorem indepPairs7OK : ∀ p∈indepPairs7,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs8 : List (Cell × Cell) := [((20,13),(20,12)),((18,16),(18,17)),((20,16),(20,15)),((18,19),(18,20)),((20,19),(20,18)),((8,14),(9,14)),((9,13),(9,14)),((9,14),(9,14)),((1,2),(0,2)),((2,1),(2,0))]
theorem indepPairs8OK : ∀ p∈indepPairs8,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs9 : List (Cell × Cell) := [((1,21),(2,21)),((2,22),(2,21)),((9,7),(9,8)),((10,8),(9,8)),((10,12),(11,12)),((11,13),(11,12)),((13,12),(13,11)),((12,10),(12,10)),((11,14),(11,15)),((12,13),(12,14))]
theorem indepPairs9OK : ∀ p∈indepPairs9,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs10 : List (Cell × Cell) := [((12,14),(12,14)),((11,12),(11,12)),((11,11),(11,12)),((12,11),(12,10)),((12,12),(11,12)),((13,11),(13,11)),((14,11),(13,11)),((14,12),(14,13)),((11,10),(11,9)),((12,9),(11,9))]
theorem indepPairs10OK : ∀ p∈indepPairs10,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs11 : List (Cell × Cell) := [((9,11),(9,11)),((9,12),(8,12)),((10,11),(9,11)),((9,9),(9,8)),((10,9),(11,9)),((11,8),(11,9)),((11,9),(11,9)),((8,6),(8,6)),((9,6),(8,6)),((8,7),(8,6))]
theorem indepPairs11OK : ∀ p∈indepPairs11,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs12 : List (Cell × Cell) := [((8,8),(9,8)),((9,8),(9,8)),((6,7),(6,8)),((5,6),(5,6)),((6,6),(5,6)),((5,7),(5,6)),((5,8),(6,8)),((6,8),(6,8)),((3,7),(3,8)),((3,6),(2,6))]
theorem indepPairs12OK : ∀ p∈indepPairs12,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs13 : List (Cell × Cell) := [((2,7),(2,6)),((3,8),(3,8)),((18,1),(18,2)),((19,2),(18,2)),((18,22),(18,23)),((19,21),(20,21)),((1,5),(0,5)),((1,8),(0,8)),((1,11),(0,11)),((1,14),(0,14))]
theorem indepPairs13OK : ∀ p∈indepPairs13,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs14 : List (Cell × Cell) := [((1,17),(0,17)),((5,1),(5,0)),((5,22),(5,21)),((8,1),(8,0)),((8,22),(8,21)),((11,1),(11,0)),((11,22),(11,21)),((14,1),(14,0)),((14,22),(14,21)),((19,5),(18,5))]
theorem indepPairs14OK : ∀ p∈indepPairs14,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs15 : List (Cell × Cell) := [((19,8),(18,8)),((19,11),(18,11)),((19,14),(18,14)),((19,17),(18,17)),((0,20),(0,20)),((0,21),(0,20)),((1,20),(0,20)),((2,20),(2,21)),((17,0),(17,0)),((18,0),(17,0))]
theorem indepPairs15OK : ∀ p∈indepPairs15,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs16 : List (Cell × Cell) := [((17,1),(17,0)),((17,2),(18,2)),((17,21),(17,21)),((17,22),(17,21)),((17,23),(18,23)),((18,23),(18,23)),((18,17),(18,17)),((18,18),(18,17)),((19,18),(20,18)),((20,17),(20,18))]
theorem indepPairs16OK : ∀ p∈indepPairs16,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs17 : List (Cell × Cell) := [((20,18),(20,18)),((0,2),(0,2)),((0,3),(0,2)),((1,3),(2,3)),((2,3),(2,3)),((0,5),(0,5)),((0,6),(0,5)),((1,6),(2,6)),((2,5),(2,6)),((2,6),(2,6))]
theorem indepPairs17OK : ∀ p∈indepPairs17,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs18 : List (Cell × Cell) := [((0,8),(0,8)),((0,9),(0,8)),((1,9),(2,9)),((2,8),(2,9)),((2,9),(2,9)),((0,11),(0,11)),((0,12),(0,11)),((1,12),(2,12)),((2,11),(2,12)),((2,12),(2,12))]
theorem indepPairs18OK : ∀ p∈indepPairs18,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs19 : List (Cell × Cell) := [((0,14),(0,14)),((0,15),(0,14)),((1,15),(2,15)),((2,14),(2,15)),((2,15),(2,15)),((0,17),(0,17)),((0,18),(0,17)),((1,18),(2,18)),((2,17),(2,18)),((2,18),(2,18))]
theorem indepPairs19OK : ∀ p∈indepPairs19,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs20 : List (Cell × Cell) := [((2,0),(2,0)),((2,2),(2,3)),((3,0),(2,0)),((3,1),(3,2)),((3,2),(3,2)),((2,21),(2,21)),((2,23),(3,23)),((3,21),(2,21)),((3,22),(3,23)),((3,23),(3,23))]
theorem indepPairs20OK : ∀ p∈indepPairs20,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs21 : List (Cell × Cell) := [((5,0),(5,0)),((5,2),(6,2)),((6,0),(5,0)),((6,1),(6,2)),((6,2),(6,2)),((5,21),(5,21)),((5,23),(6,23)),((6,21),(5,21)),((6,22),(6,23)),((6,23),(6,23))]
theorem indepPairs21OK : ∀ p∈indepPairs21,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs22 : List (Cell × Cell) := [((8,0),(8,0)),((8,2),(9,2)),((9,0),(8,0)),((9,1),(9,2)),((9,2),(9,2)),((8,21),(8,21)),((8,23),(9,23)),((9,21),(8,21)),((9,22),(9,23)),((9,23),(9,23))]
theorem indepPairs22OK : ∀ p∈indepPairs22,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs23 : List (Cell × Cell) := [((11,0),(11,0)),((11,2),(12,2)),((12,0),(11,0)),((12,1),(12,2)),((12,2),(12,2)),((11,21),(11,21)),((11,23),(12,23)),((12,21),(11,21)),((12,22),(12,23)),((12,23),(12,23))]
theorem indepPairs23OK : ∀ p∈indepPairs23,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs24 : List (Cell × Cell) := [((14,0),(14,0)),((14,2),(15,2)),((15,0),(14,0)),((15,1),(15,2)),((15,2),(15,2)),((14,21),(14,21)),((14,23),(15,23)),((15,21),(14,21)),((15,22),(15,23)),((15,23),(15,23))]
theorem indepPairs24OK : ∀ p∈indepPairs24,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs25 : List (Cell × Cell) := [((18,2),(18,2)),((18,3),(18,2)),((19,3),(20,3)),((20,2),(20,3)),((20,3),(20,3)),((18,5),(18,5)),((18,6),(18,5)),((19,6),(20,6)),((20,5),(20,6)),((20,6),(20,6))]
theorem indepPairs25OK : ∀ p∈indepPairs25,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs26 : List (Cell × Cell) := [((18,8),(18,8)),((18,9),(18,8)),((19,9),(20,9)),((20,8),(20,9)),((20,9),(20,9)),((18,11),(18,11)),((18,12),(18,11)),((18,14),(18,14)),((18,15),(18,14)),((18,20),(18,20))]
theorem indepPairs26OK : ∀ p∈indepPairs26,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs27 : List (Cell × Cell) := [((18,21),(17,21)),((19,12),(20,12)),((19,15),(20,15)),((19,20),(18,20)),((20,11),(20,12)),((20,12),(20,12)),((20,14),(20,15)),((20,15),(20,15)),((20,20),(20,21)),((20,21),(20,21))]
theorem indepPairs27OK : ∀ p∈indepPairs27,pairOK indep p := by unfold pairOK hit adjacent; decide +kernel
def indepPairs : List (Cell × Cell) := indepPairs0 ++ indepPairs1 ++ indepPairs2 ++ indepPairs3 ++ indepPairs4 ++ indepPairs5 ++ indepPairs6 ++ indepPairs7 ++ indepPairs8 ++ indepPairs9 ++ indepPairs10 ++ indepPairs11 ++ indepPairs12 ++ indepPairs13 ++ indepPairs14 ++ indepPairs15 ++ indepPairs16 ++ indepPairs17 ++ indepPairs18 ++ indepPairs19 ++ indepPairs20 ++ indepPairs21 ++ indepPairs22 ++ indepPairs23 ++ indepPairs24 ++ indepPairs25 ++ indepPairs26 ++ indepPairs27
theorem indepPairsOK : ∀ p∈indepPairs,pairOK indep p := by unfold indepPairs; exact (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ indepPairs0OK indepPairs1OK) indepPairs2OK) indepPairs3OK) indepPairs4OK) indepPairs5OK) indepPairs6OK) indepPairs7OK) indepPairs8OK) indepPairs9OK) indepPairs10OK) indepPairs11OK) indepPairs12OK) indepPairs13OK) indepPairs14OK) indepPairs15OK) indepPairs16OK) indepPairs17OK) indepPairs18OK) indepPairs19OK) indepPairs20OK) indepPairs21OK) indepPairs22OK) indepPairs23OK) indepPairs24OK) indepPairs25OK) indepPairs26OK) indepPairs27OK)
theorem indepDom : dominatesMask H indep := pairCover indep indepPairs (by decide +kernel) indepPairsOK
def indLocal0 : List Cell := [(0,0),(0,2),(0,5),(0,8),(0,11),(0,14),(0,17),(0,20),(0,23),(2,0)]
theorem indLocal0OK : ∀ p∈indLocal0,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal1 : List Cell := [(2,3),(2,6),(2,9),(2,12),(2,15),(2,18),(2,21),(3,2),(3,8),(3,23)]
theorem indLocal1OK : ∀ p∈indLocal1,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal2 : List Cell := [(5,0),(5,6),(5,21),(6,2),(6,8),(6,12),(6,14),(6,23),(8,0),(8,6)]
theorem indLocal2OK : ∀ p∈indLocal2,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal3 : List Cell := [(8,12),(8,21),(9,2),(9,8),(9,11),(9,14),(9,17),(9,23),(11,0),(11,6)]
theorem indLocal3OK : ∀ p∈indLocal3,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal4 : List Cell := [(11,9),(11,12),(11,15),(11,17),(11,21),(12,2),(12,10),(12,14),(12,23),(13,11)]
theorem indLocal4OK : ∀ p∈indLocal4,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal5 : List Cell := [(14,0),(14,9),(14,13),(14,21),(15,2),(15,23),(17,0),(17,21),(18,2),(18,5)]
theorem indLocal5OK : ∀ p∈indLocal5,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal6 : List Cell := [(18,8),(18,11),(18,14),(18,17),(18,20),(18,23),(20,0),(20,3),(20,6),(20,9)]
theorem indLocal6OK : ∀ p∈indLocal6,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal7 : List Cell := [(20,12),(20,15),(20,18),(20,21),(20,23)]
theorem indLocal7OK : ∀ p∈indLocal7,∀ q∈near p,adjacent p q → q∉indep := by unfold near adjacent; decide +kernel
def indLocal : List Cell := indLocal0 ++ indLocal1 ++ indLocal2 ++ indLocal3 ++ indLocal4 ++ indLocal5 ++ indLocal6 ++ indLocal7
theorem indLocalOK : ∀ p∈indLocal,∀ q∈near p,adjacent p q → q∉indep := by unfold indLocal; exact (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ (joinAll _ _ _ indLocal0OK indLocal1OK) indLocal2OK) indLocal3OK) indLocal4OK) indLocal5OK) indLocal6OK) indLocal7OK)
theorem indLocalEq : indLocal.toFinset=indep := by decide +kernel
theorem indGood : independent indep := by
  intro p hp q hq hAdj
  rw [←indLocalEq,List.mem_toFinset] at hp
  exact indLocalOK p hp q (hit_near p q (Or.inr hAdj)) hAdj hq
theorem ordinary_witness :
    ordinary⊆block H ∧ dominatesMask H ordinary ∧ ordinary.card=74 :=
  ⟨ordinarySubset,ordinaryDom,by decide +kernel⟩
theorem independent_witness :
    indep⊆block H ∧ dominatesMask H indep ∧ independent indep ∧ indep.card=75 :=
  ⟨indepSubset,indepDom,indGood,by decide +kernel⟩
#print axioms frame
#print axioms vertices
#print axioms ordinary_witness
#print axioms independent_witness
end PerforatedGridProofFrameGap

end
