module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

/-! Independent specification of the exact row-transfer algorithm for arbitrary finite perforated masks. Algorithm definitions are extracted verbatim from the frozen proof library. -/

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

namespace PerforatedGridProofStrip

/-- A minimum cost and its number of attaining choices, or no feasible choice. -/
abbrev Score := Option (Int × Nat)

/-- Combine two independent collections by keeping the smaller cost and adding multiplicities on a tie. -/
def merge (a b : Score) : Score :=
  match a,b with
  | none,b => b
  | a,none => a
  | some (x,n),some (y,m) =>
    if x<y then some (x,n) else if y<x then some (y,m) else some (x,n+m)

end PerforatedGridProofStrip

namespace PerforatedGridProofStripRows

/-- State: previous selected row and vertices that still require coverage. -/
abbrev Key := Nat × Nat

/-- The cost and number of attaining choices for one state. -/
abbrev Val := Int × Nat

/-- Count selected columns in the width-bit row mask. -/
def countBits (width mask : Nat) : Nat :=
  (List.range width).foldl (fun n x => n + (if mask.testBit x then 1 else 0)) 0

end PerforatedGridProofStripRows

namespace PerforatedGridProofStripTable
open PerforatedGridProofStripRows

/-- A dynamic-programming state paired with its minimum cost and count. -/
abbrev Entry := Key × Val

end PerforatedGridProofStripTable

namespace PerforatedGridProofStripDP
open PerforatedGridProofStrip PerforatedGridProofGeometry

/-- Aggregate a list of candidate scores using exact min/count merge. -/
def mergeAll : List Score → Score
  | [] => none
  | a::as => merge a (mergeAll as)

/-- The set of horizontal coordinates of vertices on the specified row. -/
def rowOf (D : Finset Cell) (y : Int) : Finset Int :=
  (D.filter (fun p=>p.2=y)).image Prod.fst

end PerforatedGridProofStripDP

namespace PerforatedGridProofStripBits

/-- Vertices of this row not covered by the current or previous selected row, including horizontal neighbours. -/
def unmetMask (row prev cur : Nat) : Nat :=
  row ^^^ (row &&& (cur ||| (cur<<<1) ||| (cur>>>1) ||| prev))

end PerforatedGridProofStripBits

namespace PerforatedGridProofStripEnum
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripDP

/-- Sparse list of state entries. -/
abbrev Plain := List Entry

/-- Insert or merge an entry with an identical state key. -/
def add (t : Plain) (a : Entry) : Plain :=
  match t with
  | [] => [a]
  | b::bs => if a.1=b.1 then
      match merge (some b.2) (some a.2) with
      | some v => (b.1,v)::bs
      | none => b::bs
    else b::add bs a

/-- Initial empty row state of cost zero and one choice. -/
def start : Plain := [((0,0),(0,1))]

/-- Merge the terminal scores with no remaining coverage obligation. -/
def observe (t : Plain) : Score :=
  mergeAll (t.map (fun (k,v)=>if k.2=0 then some v else none))

end PerforatedGridProofStripEnum

namespace PerforatedGridProofStripTrie
open PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum

/-- Binary trie for collecting entries by their encoded state. -/
inductive Trie where
  | empty
  | leaf (xs : Plain)
  | fork (left right : Trie)
  deriving Inhabited

/-- Read the sparse entries from the trie. -/
def flatten : Trie → Plain
  | .empty => []
  | .leaf xs => xs
  | .fork l r => flatten l ++ flatten r

/-- Insert an entry through the bits of its state code, merging equal keys at the leaf. -/
def insert : Nat → Nat → Trie → Entry → Trie
  | 0, _, t, a => .leaf (add (flatten t) a)
  | n+1, code, t, a =>
    let (l,r) := match t with
      | .fork l r => (l,r)
      | _ => (t,.empty)
    if code%2=0 then .fork (insert n (code/2) l a) r
    else .fork l (insert n (code/2) r a)

/-- Encode the pair of row masks as one natural number. -/
def code (W : Nat) (k : Key) : Nat := k.1+2^W*k.2

/-- Insert one state using a fixed twice-width bit depth. -/
def pushTrie (W : Nat) (t : Trie) (a : Entry) : Trie :=
  insert (2*W) (code W a.1) t a

/-- Group candidate entries by state using the binary trie. -/
def pack (W : Nat) (xs : Plain) : Plain :=
  flatten (xs.foldl (pushTrie W) .empty)

end PerforatedGridProofStripTrie

namespace PerforatedGridProofStripHistory

/-- One row transition: width, current and next row masks, independence flag and cost normalization. -/
structure Phase where
  width : Nat
  row : Nat
  next : Nat
  ind : Bool
  norm : Int
  deriving DecidableEq

end PerforatedGridProofStripHistory

namespace PerforatedGridProofStripPrecompute
open PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripTrie

/-- A row selection lies inside available vertices and, when requested, has no horizontal adjacent pair. -/
def allowed (row : Nat) (ind : Bool) (cur : Nat) : Bool :=
  cur &&& row == cur && (!ind || cur &&& (cur <<< 1) == 0)

/-- Enumerate allowed selections with their cardinalities. -/
def opts (W row : Nat) (ind : Bool) : List (Nat × Nat) :=
  ((List.range (2^W)).filter (allowed row ind)).map (fun c=>(c,countBits W c))

/-- Check inherited coverage and independence, then produce next state and cost. -/
def edgeOpt (row next : Nat) (ind : Bool) (norm : Int) (p : Key) (o : Nat × Nat) : Option (Key × Int) :=
  let cur:=o.1
  if p.2 &&& cur == p.2 && (!ind || p.1 &&& cur == 0) then
    let u:=PerforatedGridProofStripBits.unmetMask row p.1 cur
    if u &&& next == u then some ((cur,u),(o.2:Int)-norm) else none
  else none

/-- Enumerate contributions from one current entry across allowed row selections. -/
def optContribution (row next : Nat) (ind : Bool) (norm : Int) (options : List (Nat × Nat)) (a : Entry) : Plain :=
  ((options.filterMap (edgeOpt row next ind norm a.1))).map (fun e=>(e.1,(a.2.1+e.2,a.2.2)))

/-- Perform one optimized row transition with exact min/count aggregation. -/
def optStep (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) : Plain :=
  let os:=opts W row ind
  pack W (t.flatMap (optContribution row next ind norm os))

end PerforatedGridProofStripPrecompute

namespace PerforatedGridProofTransferSpec
open PerforatedGridProofGeometry PerforatedGridProofStripDP PerforatedGridProofStripEnum PerforatedGridProofStripHistory PerforatedGridProofStripPrecompute PerforatedGridProofStripTable PerforatedGridProofStripRows PerforatedGridProofStrip
def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop :=
  ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
def code : Nat → Finset Int → Nat
  | 0, _ => 0
  | W+1, R => (if (W:Int)∈R then 2^W else 0)+code W (R.erase (W:Int))
def row (H : Finset Cell) (w h i : Nat) : Nat :=
  if i<3*h then code (3*w) (rowOf (graph H) (i:Int)) else 0
def phases (H : Finset Cell) (w h : Nat) (ind : Bool) : List Phase :=
  List.ofFn (fun i:Fin (3*h)=>⟨3*w,row H w h i.val,row H w h (i.val+1),ind,0⟩)
def execute : List Phase → Plain → Plain
  | [], t => t
  | p::ps, t => execute ps (optStep p.width p.row p.next p.ind p.norm t)
def solve (H : Finset Cell) (w h : Nat) (ind : Bool) : Score :=
  observe (execute (phases H w h ind) start)
open Classical in
noncomputable def minima (H : Finset Cell) (ind : Bool) (k : Int) : Finset (Finset Cell) :=
  (graph H).powerset.filter (fun D=>dominates H D ∧ (ind=true → independent D) ∧ (D.card:Int)=k)
theorem main (H : Finset Cell) (w h : Nat) (hh:0<h)
    (bounds : ∀ x y : Int,(x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)) (ind : Bool) :
    ∃ k n, solve H w h ind=some (k,n) ∧
      (∃ D : Finset Cell,D⊆graph H ∧ dominates H D ∧ (ind=true → independent D) ∧ (D.card:Int)=k) ∧
      (∀ D : Finset Cell,D⊆graph H → dominates H D → (ind=true → independent D) → k≤(D.card:Int)) ∧
      (minima H ind k).card=n := by
  sorry -- independent challenge
end PerforatedGridProofTransferSpec

end
