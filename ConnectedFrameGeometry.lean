module

public import ConnectedFrameAssembly
public import FrameGapWitnessChunked

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def height (n : Nat) : Nat := 10*n+2
def start (j : Nat) : Int := 2+10*(j:Int)
def move (a b : Int) (p : Cell) : Cell := (p.1+a,p.2+b)
def moved (a b : Int) (S : Finset Cell) : Finset Cell := S.image (move a b)
theorem move_inj (a b : Int) : Function.Injective (move a b) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [move,Prod.mk.injEq] at h ⊢
  omega
theorem moved_card (a b : Int) (S : Finset Cell) : (moved a b S).card=S.card :=
  Finset.card_image_of_injective _ (move_inj a b)
theorem moved_mem (a b : Int) (S : Finset Cell) (x y : Int) :
    (x,y)∈moved a b S ↔ (x-a,y-b)∈S := by
  constructor
  · intro hm
    obtain ⟨⟨u,v⟩,hu,e⟩:=Finset.mem_image.mp hm
    simp only [move,Prod.mk.injEq] at e
    have eq : (x-a,y-b)=(u,v) := by simp only [Prod.mk.injEq]; omega
    rwa [eq]
  · intro hm
    exact Finset.mem_image.mpr ⟨(x-a,y-b),hm,by simp [move]⟩
theorem move_hit (a b : Int) (p q : Cell) :
    hit (move a b p) (move a b q) ↔ hit p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [move,hit,adjacent,Prod.mk.injEq]
  omega
theorem moved_block (a b : Int) (S : Finset Cell) :
    block (moved a b S)=moved (3*a) (3*b) (block S) := by
  ext p
  rcases p with ⟨x,y⟩
  rw [block_mem,moved_mem,moved_mem,block_mem]
  have hx:(x-3*a)/3=x/3-a := by omega
  have hy:(y-3*b)/3=y/3-b := by omega
  have rx:(x-3*a)%3=x%3 := by omega
  have ry:(y-3*b)%3=y%3 := by omega
  rw [hx,hy,rx,ry]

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

theorem row_mem (x y a : Int) : (x,y)∈row a ↔ 1≤x ∧ x≤9 ∧ y=a := by
  simp only [row,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    omega
  · rintro ⟨hx,hx',hy⟩
    refine ⟨(x-1).toNat,by omega,by omega,hy.symm⟩

theorem col_mem (n : Nat) (x y a : Int) :
    (x,y)∈col n a ↔ x=a ∧ 0≤y ∧ y<(height n:Int) := by
  simp only [col,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,hx,hy⟩
    omega
  · rintro ⟨hx,hy,hy'⟩
    exact ⟨y.toNat,by omega,hx.symm,by omega⟩

theorem perimeter_mem (n : Nat) (x y : Int) :
    (x,y)∈perimeter n ↔ 0≤x ∧ x≤10 ∧ 0≤y ∧ y≤10*(n:Int)+1 ∧
      (x=0 ∨ x=10 ∨ y=0 ∨ y=10*(n:Int)+1) := by
  unfold perimeter
  simp only [Finset.mem_union,col_mem,row_mem,height]
  omega

theorem connectors_mem (n : Nat) (x y : Int) :
    (x,y)∈connectors n ↔ ∃ j<n,x=1 ∧ y=start j+1 := by
  simp only [connectors,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,hx,hy⟩
    exact ⟨j,hj,hx.symm,hy.symm⟩
  · rintro ⟨j,hj,hx,hy⟩
    exact ⟨j,hj,hx.symm,hy.symm⟩

theorem module_mem (j : Nat) (x y : Int) :
    (x,y)∈module j ↔ (x-2,y-start j)∈PerforatedGridProofFrameGap.H := moved_mem _ _ _ _ _

theorem modules_mem (n : Nat) (p : Cell) :
    p∈modules n ↔ ∃ j<n,p∈module j := by
  classical
  simp [modules,Finset.mem_biUnion]

theorem module_bounds (j : Nat) (x y : Int) (hm:(x,y)∈module j) :
    2≤x ∧ x≤8 ∧ start j≤y ∧ y≤start j+7 := by
  have b:=PerforatedGridProofFrameGap.frame.bounded _ _ ((module_mem j x y).mp hm)
  omega

theorem family_frame (n : Nat) (hn:1≤n) : Frame (family n) 11 (height n) := by
  refine ⟨by decide,?_,?_,?_⟩
  · unfold height
    -- n=0 is not part of the stated family theorem.
    omega
  · intro x y hp
    simp only [family,remainder,Finset.mem_union] at hp
    rcases hp with (hf|hc)|hm
    · have h:=(perimeter_mem n x y).mp hf
      unfold height
      omega
    · obtain ⟨j,hj,hx,hy⟩:=(connectors_mem n x y).mp hc
      unfold start at hy
      unfold height
      omega
    · obtain ⟨j,hj,hjmem⟩:=(modules_mem n (x,y)).mp hm
      have hb:=module_bounds j x y hjmem
      unfold start at hb
      unfold height
      omega
  · intro x y hx hx' hy hy' hb
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    left
    apply (perimeter_mem n x y).mpr
    unfold height at *
    omega

end PerforatedGridProofConnectedFrame

end
