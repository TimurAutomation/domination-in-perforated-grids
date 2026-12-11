module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Statement of record. Definitions describe the graph or exact counting model. Deliberate theorem placeholders are only for Comparator; the Solution is compiled separately. -/

@[expose] public section

namespace PerforatedGridProofGeometry

/-- Integer lattice coordinates. -/
abbrev Cell := Int × Int

/-- The eight cells of a 3 by 3 block with its centre removed. -/
def offsets : Finset Cell :=
  {(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)}

/-- Embed one offset in its coarse block. -/
def refineCell (p : Cell × Cell) : Cell :=
  (3*p.1.1+p.2.1,3*p.1.2+p.2.2)

/-- Ordinary nearest-neighbour adjacency, equivalently Manhattan distance one. -/
def adjacent (p q : Cell) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

/-- A set of vertices containing no adjacent pair. -/
def independent (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adjacent p q

/-- Membership in the closed neighbourhood of the second vertex. -/
def hit (p q : Cell) : Prop := p=q ∨ adjacent p q

end PerforatedGridProofGeometry

namespace PerforatedGridProofResidualSpec
open PerforatedGridProofGeometry

def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
noncomputable def src (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1-1,p.2)∉H ∧ (p.1,p.2-1)∉H)
noncomputable def dst (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1+1,p.2)∉H ∧ (p.1,p.2+1)∉H)
def orient (H : Finset Cell) (w h : Nat) (fx sw : Bool) : Finset Cell :=
  H.image (fun p =>
    let x := if fx then (w:Int)-1-p.1 else p.1
    if sw then (p.2,x) else (x,p.2))
def beforeMissing (H : Finset Cell) (j : Nat) : Prop :=
  let i : Int := (j/2:Nat)
  if j%2=0 then (i,i-1)∉H else (i-1,i+1)∉H
def afterMissing (H : Finset Cell) (j : Nat) : Prop :=
  let i : Int := (j/2:Nat)
  if j%2=0 then (i+1,i)∉H else (i,i+2)∉H
def threshold (H : Finset Cell) (w h : Nat) : Prop :=
  (h=w ∨ h=w+1) ∧
  (∀ i : Nat, i<w → i<h → ((i:Int),(i:Int))∈H ∧
    (i+1<h → ((i:Int),(i:Int)+1)∈H)) ∧
  ∃ k≤w+h-2, ∀ j≤w+h-2, (beforeMissing H j → j≤k) ∧ (afterMissing H j → k≤j)
def feasible (H : Finset Cell) (w h : Nat) : Prop :=
  ∃ fx sw : Bool, threshold (orient H w h fx sw) (if sw then h else w) (if sw then w else h)

def good (H : Finset Cell) (w h : Nat) (fx sw : Bool) : Prop :=
  src (orient H w h fx sw)={(0,0)} ∧
  dst (orient H w h fx sw)={((((if sw then h else w):Nat):Int)-1,(((if sw then w else h):Nat):Int)-1)}

def goodFeasible (H : Finset Cell) (w h : Nat) : Prop :=
  ∃ fx sw : Bool, good H w h fx sw ∧
    threshold (orient H w h fx sw) (if sw then h else w) (if sw then w else h)

def exactSize (H : Finset Cell) (k : Nat) : Prop :=
  (∀ D : Finset Cell, D⊆graph H → dominates H D → k≤D.card) ∧
  ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=k

theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
      (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H) :
    (goodFeasible H w h → exactSize H (2*H.card+1)) ∧
    (¬feasible H w h → (∃ fx sw : Bool, good H w h fx sw) → exactSize H (2*H.card+2)) ∧
    (∀ D : Finset Cell, D⊆graph H → dominates H D →
      ∀ x y : Int, 0<x → x+1<(w:Int) → 0<y → y+1<(h:Int) →
      (x,y)∈H → (x,y-1)∉H → (x-1,y)∉H → (x+1,y)∉H → 2*H.card+2≤D.card) := by
  sorry -- independent challenge statement only
end PerforatedGridProofResidualSpec

end
