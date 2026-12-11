module

public import StripAlgebra
public import Frontier
public import Std.Data.HashMap

@[expose] public section

namespace PerforatedGridProofStripRows
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofStrip

/-- Pending domination after completing a row: self, horizontal neighbors and
    preceding row have been checked, but not the following row. -/
def pending (V D : Finset Cell) (x y : Int) : Prop :=
  (x,y)∈V ∧ (x,y)∉D ∧ (x-1,y)∉D ∧ (x+1,y)∉D ∧ (x,y-1)∉D

theorem domination_rows (V D : Finset Cell) :
    (∀ p∈V, ∃ q∈D, p=q ∨ adjacent p q) ↔
      (∀ x y : Int, pending V D x y → (x,y+1)∈D) := by
  constructor
  · intro hd x y h
    obtain ⟨q,hq,hit⟩:=hd (x,y) h.1
    rcases q with ⟨u,v⟩
    simp only [Prod.mk.injEq,adjacent] at hit
    have a : (u,v)=(x,y) ∨ (u,v)=(x-1,y) ∨
      (u,v)=(x+1,y) ∨ (u,v)=(x,y-1) ∨ (u,v)=(x,y+1) := by
      simp only [Prod.mk.injEq]
      omega
    rcases a with e|e|e|e|e
    · exact False.elim (h.2.1 (e ▸ hq))
    · exact False.elim (h.2.2.1 (e ▸ hq))
    · exact False.elim (h.2.2.2.1 (e ▸ hq))
    · exact False.elim (h.2.2.2.2 (e ▸ hq))
    · exact e ▸ hq
  · intro hd p hp
    rcases p with ⟨x,y⟩
    by_cases a : (x,y)∈D
    · exact ⟨_,a,Or.inl rfl⟩
    by_cases b : (x-1,y)∈D
    · exact ⟨_,b,Or.inr (by unfold adjacent; omega)⟩
    by_cases c : (x+1,y)∈D
    · exact ⟨_,c,Or.inr (by unfold adjacent; omega)⟩
    by_cases d : (x,y-1)∈D
    · exact ⟨_,d,Or.inr (by unfold adjacent; omega)⟩
    exact ⟨_,hd x y ⟨hp,a,b,c,d⟩,Or.inr (by unfold adjacent; omega)⟩

theorem independence_rows (D : Finset Cell) :
    independent D ↔
      (∀ x y : Int, (x,y)∈D → (x+1,y)∉D ∧ (x,y+1)∉D) := by
  constructor
  · intro hi x y hm
    exact ⟨fun hn=>hi _ hm _ hn (by unfold adjacent; omega),
      fun hn=>hi _ hm _ hn (by unfold adjacent; omega)⟩
  · intro hi p hp q hq ha
    rcases p with ⟨x,y⟩
    rcases q with ⟨u,v⟩
    change (y=v ∧ (x+1=u ∨ u+1=x)) ∨ (x=u ∧ (y+1=v ∨ v+1=y)) at ha
    rcases ha with ⟨e,f|f⟩|⟨e,f|f⟩
    · subst v; subst u; exact (hi x y hp).1 hq
    · subst v; subst x; exact (hi u y hq).1 hp
    · subst u; subst v; exact (hi x y hp).2 hq
    · subst u; subst y; exact (hi x v hq).2 hp

/-- Exact fine occupancy for every full coarse rectangle. In the middle
    row of a block the middle column is absent. -/
theorem full_row_shape (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (x y : Int) :
    (x,y)∈block H ↔ 0≤x ∧ x<3*(w:Int) ∧ 0≤y ∧ y<3*(h:Int) ∧
      ¬(x%3=1 ∧ y%3=1) := by
  rw [block_mem]
  constructor
  · rintro ⟨hp,hn⟩
    have b:=F.bounded _ _ hp
    exact ⟨by omega,by omega,by omega,by omega,hn⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨full _ _ (by omega) (by omega) (by omega) (by omega),e⟩

/-- Executable exact integer transfer. This computation uses no MILP,
    no floating point, and no externally generated transition table. -/
abbrev Key := Nat × Nat
abbrev Val := Int × Nat
abbrev Table := Std.HashMap Key Val

def countBits (width mask : Nat) : Nat :=
  (List.range width).foldl (fun n x => n + (if mask.testBit x then 1 else 0)) 0

def candidates (width row : Nat) (ind : Bool) : Array (Nat × Nat × Nat) := Id.run do
  let mut a := #[]
  for m in [:2^width] do
    if m &&& row == m && (!ind || m &&& (m <<< 1) == 0) then
      a := a.push (m,countBits width m,m ||| (m <<< 1) ||| (m >>> 1))
  return a

def transfer (row nextRow : Nat) (ind : Bool) (norm : Int)
    (opts : Array (Nat × Nat × Nat)) (t : Table) : Table := Id.run do
  let mut out : Table := {}
  for ((prev,need),(cost,ways)) in t.toList do
    for (cur,size,localCover) in opts do
      if need &&& cur == need && (!ind || prev &&& cur == 0) then
        let unmet := row ^^^ (row &&& (localCover ||| prev))
        if unmet &&& nextRow == unmet then
          let key := (cur,unmet)
          let val := cost + (size:Int) - norm
          match merge (out[key]?) (some (val,ways)) with
          | some v => out := out.insert key v
          | none => pure ()
  return out

def fullMask (w : Nat) : Nat := 2^(3*w)-1

def midMask (w : Nat) : Nat :=
  (List.range (3*w)).foldl (fun a x => if x%3==1 then a else a ||| (1<<<x)) 0

def cycle (w : Nat) (ind : Bool) (t : Table) : Table :=
  let f:=fullMask w
  let m:=midMask w
  let a:=candidates (3*w) f ind
  let b:=candidates (3*w) m ind
  transfer f f ind (2*w:Int) a (transfer m f ind 0 b (transfer f m ind 0 a t))

def initial : Table := ({} : Table).insert (0,0) (0,1)

def state (w : Nat) (ind : Bool) : Nat → Table
  | 0 => initial
  | n+1 => cycle w ind (state w ind n)

def same (a b : Table) : Bool :=
  a.size==b.size && a.toList.all (fun (k,v) => b[k]? == some v)

def terminal (t : Table) : Score :=
  t.toList.foldl (fun s (k,v) => if k.2=0 then merge s (some v) else s) none

def check (w : Nat) (ind : Bool) (first last expectedStates expectedCount : Nat) : IO Unit := do
  let mut t := initial
  let mut frozen := initial
  for n in [1:last+1] do
    t := cycle w ind t
    if n == first then frozen := t
    IO.println s!"LEAN_STRIP {w} {ind} {n} states={t.size} terminal={repr (terminal t)}"
  unless same frozen t do throw (IO.userError "full vector mismatch")
  unless t.size == expectedStates && terminal t == some (2,expectedCount) do
    throw (IO.userError "terminal certificate mismatch")
  let key := t.toList.head!.1
  let val := t.toList.head!.2
  let mutated := t.insert key (val.1,val.2+1)
  if same t mutated then throw (IO.userError "wrong multiplicity accepted")
  IO.println s!"LEAN_STRIP_CERTIFICATE_PASS {w} {ind} {first} {last} {expectedCount}"

#print axioms domination_rows
#print axioms independence_rows
#print axioms full_row_shape
end PerforatedGridProofStripRows

def main (args : List String) : IO Unit := do
  if args.contains "narrow" then
    PerforatedGridProofStripRows.check 1 true 4 5 10 18
    PerforatedGridProofStripRows.check 1 false 4 5 13 98
    PerforatedGridProofStripRows.check 2 true 5 6 55 128
    PerforatedGridProofStripRows.check 2 false 7 8 139 992
  else
    PerforatedGridProofStripRows.check 3 true 7 8 325 1152
    PerforatedGridProofStripRows.check 3 false 9 10 1490 7098

end
