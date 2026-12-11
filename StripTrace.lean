module

public import StripBridge

@[expose] public section

namespace PerforatedGridProofStripTrace
open PerforatedGridProofGeometry PerforatedGridProofStripDP PerforatedGridProofStripBridge PerforatedGridProofStripRows

abbrev Row := Finset Int
abbrev RowState := Row × Row

def pendingRow (row prev cur : Row) : Row :=
  row.filter (fun x=>x∉cur ∧ x-1∉cur ∧ x+1∉cur ∧ x∉prev)

theorem pendingRow_mem (row prev cur : Row) (x : Int) :
    x∈pendingRow row prev cur ↔ x∈row ∧ x∉cur ∧ x-1∉cur ∧ x+1∉cur ∧ x∉prev := by
  simp [pendingRow]

def trace (n : Nat) (V : Finset Cell) (R : Nat→Row) (y : Int) : RowState :=
  (extended n R y,pendingRow (rowOf V y) (extended n R (y-1)) (extended n R y))

/-- The exact local transition over sets, independently of the executable
    bitmask/HashMap implementation. A step checks all previous pending sites. -/
def legal (row nextRow : Row) (ind : Bool) (prev cur : RowState) : Prop :=
  cur.1⊆row ∧ prev.2⊆cur.1 ∧
  (ind=true → (∀ x∈cur.1,x+1∉cur.1) ∧ (∀ x∈prev.1,x∉cur.1)) ∧
  cur.2=pendingRow row prev.1 cur.1 ∧ cur.2⊆nextRow

theorem trace_exact (n : Nat) (V : Finset Cell) (R : Nat→Row) (ind : Bool) :
    admissible n V R ind ↔
      ∀ y : Int, legal (rowOf V y) (rowOf V (y+1)) ind (trace n V R (y-1)) (trace n V R y) := by
  constructor
  · rintro ⟨sub,dom,indep⟩ y
    unfold legal
    refine ⟨?_,?_,?_,rfl,?_⟩
    · intro x hx
      exact (rowOf_mem V x y).mpr (sub x y hx)
    · intro x hx
      change x∈pendingRow (rowOf V (y-1)) (extended n R (y-1-1)) (extended n R (y-1)) at hx
      obtain ⟨a,b,c,d,e⟩:=(pendingRow_mem _ _ _ _).mp hx
      have h:=dom x (y-1) ((rowOf_mem _ _ _).mp a) b c d e
      change x∈extended n R y
      simpa only [show y-1+1=y by omega] using h
    · intro hi
      exact ⟨fun x hx=>(indep hi x y hx).1,
        fun x hx=>by
          have h:=(indep hi x (y-1) hx).2
          change x∉extended n R y
          simpa only [show y-1+1=y by omega] using h⟩
    · intro x hx
      obtain ⟨a,b,c,d,e⟩:=(pendingRow_mem _ _ _ _).mp hx
      exact (rowOf_mem _ _ _).mpr (sub x (y+1) (dom x y ((rowOf_mem _ _ _).mp a) b c d e))
  · intro steps
    refine ⟨?_,?_,?_⟩
    · intro x y hx
      exact (rowOf_mem _ _ _).mp ((steps y).1 hx)
    · intro x y a b c d e
      have m : x∈(trace n V R y).2 :=
        (pendingRow_mem _ _ _ _).mpr ⟨(rowOf_mem _ _ _).mpr a,b,c,d,e⟩
      have h:=(steps (y+1)).2.1
      rw [show y+1-1=y by omega] at h
      exact h m
    · intro hi x y hx
      have a:=((steps y).2.2.1 hi).1 x hx
      have b:=((steps (y+1)).2.2.1 hi).2
      rw [show y+1-1=y by omega] at b
      exact ⟨a,b x hx⟩

/-- A sequence of legal states cannot invent additional histories with the
    same selected rows: the pending row is uniquely forced. -/
theorem trace_unique (n : Nat) (V : Finset Cell) (R : Nat→Row) (ind : Bool)
    (S : Int→RowState)
    (chosen : ∀ y : Int, (S y).1=extended n R y)
    (steps : ∀ y : Int,legal (rowOf V y) (rowOf V (y+1)) ind (S (y-1)) (S y)) :
    S=trace n V R := by
  funext y
  apply Prod.ext
  · exact chosen y
  · have h:=(steps y).2.2.2.1
    rw [chosen (y-1),chosen y] at h
    exact h

theorem trace_outside (n : Nat) (V : Finset Cell) (R : Nat→Row)
    (bounded : ∀ p∈V,0≤p.2 ∧ p.2<(n:Int))
    (y : Int) (out : y<0 ∨ (n:Int)≤y) :
    trace n V R y=(∅,∅) := by
  have h : ¬ (0≤y ∧ y<(n:Int)) := by omega
  have row : rowOf V y=∅ := by
    ext x
    simp only [rowOf_mem,Finset.notMem_empty,iff_false]
    intro m
    exact h (bounded (x,y) m)
  unfold trace
  simp [extended,h,row,pendingRow]

theorem last_pending_empty (n : Nat) (V : Finset Cell) (R : Nat→Row) (ind : Bool)
    (bound : ∀ p∈V,0≤p.2 ∧ p.2<(n:Int))
    (adm : admissible n V R ind) :
    (trace n V R ((n:Int)-1)).2=∅ := by
  have h:=(trace_exact n V R ind).mp adm ((n:Int)-1)
  have row : rowOf V (n:Int)=∅ := by
    ext x
    simp only [rowOf_mem,Finset.notMem_empty,iff_false]
    intro m
    have e:=bound (x,n) m
    omega
  have sub:=h.2.2.2.2
  rw [show (n:Int)-1+1=n by omega,row] at sub
  exact Finset.subset_empty.mp sub

/-- Exact input/output theorem: local transitions characterize original
    covers, with no assumption on occupancy shape or number of rows. -/
theorem graph_trace_exact (n : Nat) (V : Finset Cell) (R : Nat→Row) (ind : Bool) :
    (∀ y : Int,legal (rowOf V y) (rowOf V (y+1)) ind (trace n V R (y-1)) (trace n V R y)) ↔
      assemble n R⊆V ∧
      (∀ p∈V,∃ q∈assemble n R,p=q ∨ adjacent p q) ∧
      (ind=true → independent (assemble n R)) :=
  (trace_exact n V R ind).symm.trans (admissible_exact n V R ind)

#print axioms trace_exact
#print axioms trace_unique
#print axioms trace_outside
#print axioms last_pending_empty
#print axioms graph_trace_exact
end PerforatedGridProofStripTrace

end
