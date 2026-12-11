module

public import StripReplay

@[expose] public section

namespace PerforatedGridProofStripEnum
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripBits PerforatedGridProofStripTrace PerforatedGridProofStripDP

def edgeChoice (width row nextRow : Nat) (ind : Bool) (norm : Int) (p : Key) (cur : Nat) :
    Option (Key × Int) :=
  if cur &&& row == cur && (!ind || cur &&& (cur<<<1) == 0) &&
       p.2 &&& cur == p.2 && (!ind || p.1 &&& cur == 0) then
      let unmet:=unmetMask row p.1 cur
      if unmet &&& nextRow == unmet then some ((cur,unmet),(countBits width cur:Int)-norm)
      else none
    else none

theorem choice_exact (W row next : Nat) (ind : Bool) (norm : Int) (p : Key) (cur : Nat) (q : Key) (c : Int) :
    edgeChoice W row next ind norm p cur=some (q,c) ↔
    (cur &&& row=cur ∧ p.2 &&& cur=p.2 ∧
      (ind=true → cur &&& (cur<<<1)=0 ∧ p.1 &&& cur=0) ∧
      unmetMask row p.1 cur &&& next=unmetMask row p.1 cur) ∧
    q=(cur,unmetMask row p.1 cur) ∧ c=(countBits W cur:Int)-norm := by
  cases ind <;>
    by_cases a : cur &&& row=cur <;>
    by_cases b : p.2 &&& cur=p.2 <;>
    by_cases d : cur &&& (cur<<<1)=0 <;>
    by_cases e : p.1 &&& cur=0 <;>
    by_cases f : unmetMask row p.1 cur &&& next=unmetMask row p.1 cur <;>
    simp [edgeChoice,a,b,d,e,f,Prod.mk.injEq,eq_comm (a:=c),eq_comm (a:=q.1),eq_comm (a:=q.2)]
  all_goals
    intro _
    exact eq_comm

theorem edges_exact (W row next : Nat) (ind : Bool) (norm : Int) (p q : Key) (c : Int) :
    (q,c)∈edges W row next ind norm p ↔
      q.1<2^W ∧ edgeChoice W row next ind norm p q.1=some (q,c) := by
  change (q,c)∈(List.range (2^W)).filterMap (edgeChoice W row next ind norm p) ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,he⟩
    have eq: q.1=k := congrArg Prod.fst ((choice_exact W row next ind norm p k q c).mp he).2.1
    subst k
    exact ⟨List.mem_range.mp hk,he⟩
  · rintro ⟨hk,he⟩
    exact ⟨q.1,List.mem_range.mpr hk,he⟩

/-- A transparent sparse table. No opaque HashMap operations in the numerical checker. -/
abbrev Plain := List Entry

def get (t : Plain) (q : Key) : Score :=
  mergeAll (scoresAt t q)

/-- Preserve a single record per key using exact min/count merge. -/
def add (t : Plain) (a : Entry) : Plain :=
  match t with
  | [] => [a]
  | b::bs => if a.1=b.1 then
      match merge (some b.2) (some a.2) with
      | some v => (b.1,v)::bs
      | none => b::bs
    else b::add bs a

theorem get_cons (b : Entry) (bs : Plain) (q : Key) :
    get (b::bs) q=if b.1=q then merge (some b.2) (get bs q) else get bs q := by
  by_cases h:b.1=q <;> simp [get,scoresAt,h,mergeAll]

theorem add_get (t : Plain) (a : Entry) (q : Key) :
    get (add t a) q=if a.1=q then merge (get t q) (some a.2) else get t q := by
  induction t with
  | nil =>
    by_cases h:a.1=q <;> simp [add,get,scoresAt,mergeAll,merge_none,merge,h]
  | cons b bs ih =>
    unfold add
    by_cases h:a.1=b.1
    · rw [if_pos h]
      obtain ⟨v,hv⟩:=merge_some_nonempty (some b.2) a.2
      rw [hv,get_cons,get_cons]
      by_cases hq:b.1=q
      · simp [h,hq]
        rw [←hv,merge_assoc,merge_comm (some a.2) (get bs q),←merge_assoc]
      · have aq:a.1≠q := by simpa [h] using hq
        simp [hq,aq]
    · rw [if_neg h,get_cons,get_cons,ih]
      by_cases aq:a.1=q <;> by_cases bq:b.1=q
      · exact False.elim (h (aq.trans bq.symm))
      · simp [aq,bq]
      · simp [aq,bq]
      · simp [aq,bq]

theorem fold_add_get (xs : Plain) (t : Plain) (q : Key) :
    get (xs.foldl add t) q=merge (get t q) (get xs q) := by
  induction xs generalizing t with
  | nil => simp [get,scoresAt,mergeAll,merge_none]
  | cons a xs ih =>
    rw [List.foldl_cons,ih,add_get,get_cons]
    by_cases h:a.1=q
    · simp [h,merge_assoc]
    · simp [h]

def step (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) : Plain :=
  (t.flatMap (contributions W row next ind norm)).foldl add []

def cycle (w : Nat) (ind : Bool) (t : Plain) : Plain :=
  let f:=fullMask w
  let m:=midMask w
  step (3*w) f f ind (2*w:Int) (step (3*w) m f ind 0 (step (3*w) f m ind 0 t))

def start : Plain := [((0,0),(0,1))]

def run (w : Nat) (ind : Bool) : Nat→Plain
  | 0=>start
  | n+1=>cycle w ind (run w ind n)

def observe (t : Plain) : Score :=
  mergeAll (t.map (fun (k,v)=>if k.2=0 then some v else none))

def equal (a b : Plain) : Bool :=
  a.all (fun (k,_)=>get a k==get b k) && b.all (fun (k,_)=>get a k==get b k)

#print axioms edges_exact
#print axioms fold_add_get
end PerforatedGridProofStripEnum

end
