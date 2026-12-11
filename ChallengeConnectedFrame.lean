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

namespace PerforatedGridProofGeneral
open PerforatedGridProofGeometry

/-- Refine each coarse coordinate by the supplied set of offsets. -/
def layer (H T : Finset Cell) : Finset Cell := (H ×ˢ T).image refineCell

/-- Vertices of the perforated graph associated with the coarse mask. -/
def block (H : Finset Cell) := layer H offsets

/-- Every refined vertex is hit by a chosen vertex; containment in the graph is stated separately. -/
def dominatesMask (H D : Finset Cell) : Prop :=
  ∀ p∈block H, ∃ q∈D, hit p q

/-- A finite mask in a rectangle of coarse width and height at least three, containing every boundary block. -/
structure Frame (H : Finset Cell) (w h : Nat) : Prop where
  wide : 3≤w
  tall : 3≤h
  bounded : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)
  border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
    (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H

end PerforatedGridProofGeneral

namespace PerforatedGridProofFrameGap
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,2),(1,7),(2,0),(2,2),(2,4),(2,7),(3,0),(3,2),(3,3),(3,4),(3,5),(3,7),(4,0),(4,3),(4,4),(4,7),(5,0),(5,7),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7)}
end PerforatedGridProofFrameGap

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral
def height (n : Nat) : Nat := 10*n+2
def start (j : Nat) : Int := 2+10*(j:Int)
def move (a b : Int) (p : Cell) : Cell := (p.1+a,p.2+b)
def moved (a b : Int) (S : Finset Cell) : Finset Cell := S.image (move a b)
def row (y : Int) : Finset Cell := (Finset.range 9).image (fun i : Nat => ((i:Int)+1,y))
def col (n : Nat) (x : Int) : Finset Cell := (Finset.range (height n)).image (fun i : Nat => (x,(i:Int)))
def perimeter (n : Nat) : Finset Cell :=
  (col n 0 ∪ col n 10) ∪ (row 0 ∪ row (height n-1 : Nat))
def connectors (n : Nat) : Finset Cell :=
  (Finset.range n).image (fun j => (1,start j+1))
def module (j : Nat) : Finset Cell := moved 2 (start j) PerforatedGridProofFrameGap.H
def modules (n : Nat) : Finset Cell := (Finset.range n).biUnion module
def remainder (n : Nat) : Finset Cell := perimeter n ∪ connectors n
def family (n : Nat) : Finset Cell := remainder n ∪ modules n

inductive Walk (H : Finset Cell) (p : Cell) : Cell → Prop
  | nil : p∈H → Walk H p p
  | step {q r : Cell} : Walk H p q → r∈H → adjacent q r → Walk H p r

theorem main (n : Nat) (hn:1≤n) :
    Frame (family n) 11 (height n) ∧
    (∀ p∈family n, Walk (family n) (0,0) p) ∧
    (family n).card=56*n+22 ∧
    (∃ D : Finset Cell, D⊆block (family n) ∧ dominatesMask (family n) D ∧ D.card≤116*n+46) ∧
    (∀ D : Finset Cell, D⊆block (family n) → dominatesMask (family n) D →
      independent D → 117*n+44-n/2≤D.card) := by
  sorry -- statement-only challenge
end PerforatedGridProofConnectedFrame

end
