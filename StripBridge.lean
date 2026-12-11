module

public import StripDP
public import Mathlib.Data.Finset.Sigma

@[expose] public section

namespace PerforatedGridProofStripBridge
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStripDP PerforatedGridProofStrip PerforatedGridProofStripRows

/-- Each chosen vertex appears in exactly one row. This construction is
    inverse to slicing into rows, including empty rows. -/
def assemble (n : Nat) (R : Nat → Finset Int) : Finset Cell :=
  ((Finset.range n).sigma (fun y=>R y)).image (fun p=>(p.2,(p.1:Int)))

theorem assemble_mem (n : Nat) (R : Nat → Finset Int) (x y : Int) :
    (x,y)∈assemble n R ↔ ∃ k<n, (k:Int)=y ∧ x∈R k := by
  constructor
  · intro hm
    obtain ⟨⟨k,u⟩,hp,he⟩:=Finset.mem_image.mp hm
    obtain ⟨hk,hu⟩:=Finset.mem_sigma.mp hp
    change (u,(k:Int))=(x,y) at he
    have a:=congrArg Prod.fst he
    have b:=congrArg Prod.snd he
    dsimp at a b
    exact ⟨k,Finset.mem_range.mp hk,b,a ▸ hu⟩
  · rintro ⟨k,hk,rfl,hx⟩
    exact Finset.mem_image.mpr ⟨⟨k,x⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk,hx⟩,rfl⟩

theorem row_assemble (n : Nat) (R : Nat→Finset Int) (k : Nat) (hk : k<n) :
    rowOf (assemble n R) (k:Int)=R k := by
  ext x
  rw [rowOf_mem,assemble_mem]
  constructor
  · rintro ⟨j,hj,he,hx⟩
    have eq : j=k := by omega
    simpa [eq] using hx
  · intro hx
    exact ⟨k,hk,rfl,hx⟩

theorem assemble_row (n : Nat) (D : Finset Cell)
    (bounded : ∀ p∈D, 0≤p.2 ∧ p.2<(n:Int)) :
    assemble n (fun k=>rowOf D (k:Int))=D := by
  ext p
  rcases p with ⟨x,y⟩
  rw [assemble_mem]
  simp only [rowOf_mem]
  constructor
  · rintro ⟨k,hk,rfl,hx⟩
    exact hx
  · intro h
    have hb:=bounded (x,y) h
    have eq : (y.toNat:Int)=y := by omega
    refine ⟨y.toNat,by omega,eq,?_⟩
    simpa only [eq] using h

theorem assemble_card (n : Nat) (R : Nat→Finset Int) :
    (assemble n R).card=∑ k ∈ Finset.range n,(R k).card := by
  unfold assemble
  rw [Finset.card_image_of_injective]
  · exact Finset.card_sigma _ _
  · intro a b he
    rcases a with ⟨k,x⟩
    rcases b with ⟨j,y⟩
    have hx:=congrArg Prod.fst he
    have hy:=congrArg Prod.snd he
    dsimp at hx hy
    have hk : k=j := by omega
    subst j
    subst y
    rfl

theorem row_card_sum (n : Nat) (D : Finset Cell)
    (bounded : ∀ p∈D, 0≤p.2 ∧ p.2<(n:Int)) :
    D.card=∑ k ∈ Finset.range n,(rowOf D (k:Int)).card := by
  rw [←assemble_card n (fun k=>rowOf D (k:Int)),assemble_row n D bounded]

/-- Complete row functions on the integer axis, with empty rows outside
    the finite range. This includes both boundary conditions. -/
def extended (n : Nat) (R : Nat→Finset Int) (y : Int) : Finset Int :=
  if 0≤y ∧ y<(n:Int) then R y.toNat else ∅

theorem extended_mem (n : Nat) (R : Nat→Finset Int) (x y : Int) :
    x∈extended n R y ↔ (x,y)∈assemble n R := by
  rw [assemble_mem]
  unfold extended
  split
  · rename_i h
    constructor
    · intro hx
      exact ⟨y.toNat,by omega,by omega,hx⟩
    · rintro ⟨k,hk,he,hx⟩
      have e : k=y.toNat := by omega
      simpa [e] using hx
  · rename_i h
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨k,hk,he,hx⟩
    exact h (by omega)

def admissible (n : Nat) (V : Finset Cell) (R : Nat→Finset Int) (ind : Bool) : Prop :=
  (∀ x y : Int, x∈extended n R y → (x,y)∈V) ∧
  (∀ x y : Int, (x,y)∈V → x∉extended n R y → x-1∉extended n R y →
     x+1∉extended n R y → x∉extended n R (y-1) → x∈extended n R (y+1)) ∧
  (ind=true → ∀ x y : Int, x∈extended n R y →
     x+1∉extended n R y ∧ x∉extended n R (y+1))

theorem admissible_exact (n : Nat) (V : Finset Cell) (R : Nat→Finset Int) (ind : Bool) :
    admissible n V R ind ↔ assemble n R⊆V ∧
      (∀ p∈V,∃ q∈assemble n R,p=q ∨ adjacent p q) ∧
      (ind=true → independent (assemble n R)) := by
  unfold admissible
  simp only [extended_mem]
  rw [domination_rows,independence_rows]
  unfold pending
  constructor
  · rintro ⟨sub,dom,indep⟩
    refine ⟨?_,?_,indep⟩
    · rintro ⟨x,y⟩ hp
      exact sub x y hp
    · intro x y ⟨a,b,c,d,e⟩
      exact dom x y a b c d e
  · rintro ⟨sub,dom,indep⟩
    exact ⟨fun x y hp=>sub hp,fun x y a b c d e=>dom x y ⟨a,b,c,d,e⟩,indep⟩

/-- Finite row arrays are literally in bijection with original sets whose
    vertical coordinate is in range. No arbitrary values outside the range
    are counted. -/
def decode (n : Nat) (R : Fin n → Finset Int) : Finset Cell :=
  assemble n (fun k=>if h:k<n then R ⟨k,h⟩ else ∅)

def encode (n : Nat) (D : Finset Cell) : Fin n→Finset Int :=
  fun k=>rowOf D (k.val:Int)

theorem encode_decode (n : Nat) (R : Fin n→Finset Int) :
    encode n (decode n R)=R := by
  funext k
  unfold encode decode
  rw [row_assemble _ _ k.val k.isLt]
  simp [k.isLt]

theorem decode_encode (n : Nat) (D : Finset Cell)
    (bounded : ∀ p∈D, 0≤p.2 ∧ p.2<(n:Int)) :
    decode n (encode n D)=D := by
  unfold decode encode
  ext p
  rcases p with ⟨x,y⟩
  rw [assemble_mem]
  constructor
  · rintro ⟨k,hk,rfl,hx⟩
    simpa [hk,rowOf_mem] using hx
  · intro hm
    have h:=bounded (x,y) hm
    let k:=y.toNat
    have hk:k<n := by dsimp [k]; omega
    have e:(k:Int)=y := by dsimp [k]; omega
    refine ⟨k,hk,e,?_⟩
    simp only [dif_pos hk,rowOf_mem,e]
    exact hm

theorem decode_injective (n : Nat) : Function.Injective (decode n) := by
  intro R S h
  have e:=congrArg (encode n) h
  simpa only [encode_decode] using e

#print axioms assemble_card
#print axioms row_card_sum
#print axioms admissible_exact
#print axioms encode_decode
#print axioms decode_encode
#print axioms decode_injective
end PerforatedGridProofStripBridge

end
