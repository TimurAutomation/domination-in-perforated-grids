module

public import StripHistory

@[expose] public section

namespace PerforatedGridProofStripIndex
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripHistory

def emptyEdge : Edge := ((0,0),0)

def atEdge (es : List Edge) (i : Nat) : Edge :=
  es[i]?.getD emptyEdge

def before (p : Key) (es : List Edge) (i : Nat) : Key :=
  if i=0 then p else (atEdge es (i-1)).1

theorem atEdge_zero (e : Edge) (es : List Edge) :
    atEdge (e::es) 0=e := rfl

theorem atEdge_succ (e : Edge) (es : List Edge) (i : Nat) :
    atEdge (e::es) (i+1)=atEdge es i := rfl

theorem before_succ (p : Key) (e : Edge) (es : List Edge) (i : Nat) :
    before p (e::es) (i+1)=before e.1 es i := by
  cases i with
  | zero => rfl
  | succ i => rfl

theorem valid_index (ps : List Phase) (p : Key) (es : List Edge) :
    valid ps p es ↔ es.length=ps.length ∧
      ∀ i : Nat, ∀ hi:i<ps.length, atEdge es i∈outgoing ps[i] (before p es i) := by
  induction ps generalizing p es with
  | nil => simp [valid]
  | cons ph ps ih =>
    cases es with
    | nil => simp [valid]
    | cons e es =>
      constructor
      · intro h
        obtain ⟨len,steps⟩:=(ih e.1 es).mp h.2
        refine ⟨by simp [len],?_⟩
        intro i hi
        cases i with
        | zero => exact h.1
        | succ i =>
          rw [atEdge_succ,before_succ]
          exact steps i (by simpa using hi)
      · rintro ⟨len,steps⟩
        refine ⟨steps 0 (by simp), (ih e.1 es).mpr ⟨by simpa using len,?_⟩⟩
        intro i hi
        have z:=steps (i+1) (by simpa using hi)
        simpa only [atEdge_succ,before_succ,List.getElem_cons_succ] using z

def rowMask (w i : Nat) : Nat :=
  if i%3=1 then midMask w else fullMask w

def phaseAt (w : Nat) (ind : Bool) (i : Nat) : Phase :=
  ⟨3*w,rowMask w i,rowMask w (i+1),ind,if i%3=2 then (2*w:Int) else 0⟩

theorem schedule_length (w : Nat) (ind : Bool) (h : Nat) :
    (schedule w ind h).length=3*h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [schedule,phases,ih]; omega

theorem phaseAt_period (w : Nat) (ind : Bool) (h i : Nat) :
    phaseAt w ind (3*h+i)=phaseAt w ind i := by
  have r:(3*h+i)%3=i%3 := by omega
  have s:(3*h+i+1)%3=(i+1)%3 := by omega
  simp [phaseAt,rowMask,r,s]

theorem phaseAt_small (w : Nat) (ind : Bool) (i : Nat) (hi:i<3) :
    (phases w ind)[i]'(by simpa [phases] using hi)=phaseAt w ind i := by
  have h:i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl|rfl|rfl <;> rfl

theorem schedule_at_opt (w : Nat) (ind : Bool) (h i : Nat)
    (hi:i<3*h) : (schedule w ind h)[i]?=some (phaseAt w ind i) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [schedule]
    by_cases lo:i<(schedule w ind h).length
    · rw [List.getElem?_append_left lo]
      exact ih (by simpa only [schedule_length] using lo)
    · have j:i-3*h<3 := by
        rw [schedule_length] at lo
        omega
      have ie:i=3*h+(i-3*h) := by rw [schedule_length] at lo; omega
      rw [List.getElem?_append_right (by omega),schedule_length]
      have hj:i-3*h<(phases w ind).length := by simpa [phases] using j
      rw [List.getElem?_eq_getElem hj,phaseAt_small w ind _ j]
      rw [←phaseAt_period w ind h (i-3*h),←ie]

theorem schedule_at (w : Nat) (ind : Bool) (h i : Nat)
    (hi:i<(schedule w ind h).length) :
    (schedule w ind h)[i]=phaseAt w ind i := by
  have z:=schedule_at_opt w ind h i (by simpa only [schedule_length] using hi)
  rw [List.getElem?_eq_getElem hi] at z
  exact Option.some.inj z

theorem schedule_valid (w : Nat) (ind : Bool) (h : Nat) (es : List Edge) :
    valid (schedule w ind h) (0,0) es ↔ es.length=3*h ∧
    ∀ i<3*h, atEdge es i∈outgoing (phaseAt w ind i) (before (0,0) es i) := by
  rw [valid_index]
  constructor
  · rintro ⟨len,steps⟩
    refine ⟨by simpa only [schedule_length] using len,?_⟩
    intro i hi
    have z:=steps i (by simpa only [schedule_length] using hi)
    rwa [schedule_at] at z
  · rintro ⟨len,steps⟩
    refine ⟨by simpa only [schedule_length] using len,?_⟩
    intro i hi
    rw [schedule_at]
    exact steps i (by simpa only [schedule_length] using hi)

theorem finish_last (a : PerforatedGridProofStripTable.Entry) (es : List Edge) :
    (finish a es).1=if es=[] then a.1 else (atEdge es (es.length-1)).1 := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons f es =>
      rw [finish_cons,ih]
      rfl

theorem accepted_iff (w : Nat) (ind : Bool) (h : Nat) (es : List Edge) (hh:0<h) :
    es∈acceptedHistory w ind h ↔ es.length=3*h ∧
      (∀ i<3*h, atEdge es i∈outgoing (phaseAt w ind i) (before (0,0) es i)) ∧
      (atEdge es (3*h-1)).1.2=0 := by
  unfold acceptedHistory
  rw [List.mem_filter,walk_mem,schedule_valid]
  constructor
  · rintro ⟨⟨len,steps⟩,last⟩
    have ne:es≠[] := by intro e; simp [e] at len; omega
    have eq:(finish initialEntry es).1=(atEdge es (3*h-1)).1 := by
      rw [finish_last,if_neg ne,len]
    refine ⟨len,steps,?_⟩
    have z: (finish initialEntry es).1.2=0 := by simpa using last
    simpa only [eq] using z
  · rintro ⟨len,steps,last⟩
    have ne:es≠[] := by intro e; simp [e] at len; omega
    have eq:(finish initialEntry es).1=(atEdge es (3*h-1)).1 := by
      rw [finish_last,if_neg ne,len]
    refine ⟨⟨len,steps⟩,?_⟩
    simp [eq,last]

#print axioms valid_index
#print axioms schedule_at
#print axioms accepted_iff
end PerforatedGridProofStripIndex

end
