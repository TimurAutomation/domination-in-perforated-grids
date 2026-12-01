import Generalization

namespace M11FrameGap
open M11Geometry
def H : Finset Cell := {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,2),(1,7),(2,0),(2,2),(2,4),(2,7),(3,0),(3,2),(3,3),(3,4),(3,5),(3,7),(4,0),(4,3),(4,4),(4,7),(5,0),(5,7),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7)}
end M11FrameGap

namespace M11ConnectedFrame
open M11Geometry M11General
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
def module (j : Nat) : Finset Cell := moved 2 (start j) M11FrameGap.H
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
end M11ConnectedFrame
