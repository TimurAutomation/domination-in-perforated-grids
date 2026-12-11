module

public import StripTable

@[expose] public section

namespace PerforatedGridProofStripReplay
open PerforatedGridProofStrip PerforatedGridProofStripDP PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripBits

theorem lookup_perm (a b : Table) (h : ∀ q : Key,a[q]?=b[q]?) :
    a.toList.Perm b.toList :=
  (Std.HashMap.Equiv.of_forall_getElem?_eq h).toList_perm

theorem transfer_congr (width row nextRow : Nat) (ind : Bool) (norm : Int) (a b : Table)
    (h : ∀ q : Key,a[q]?=b[q]?) :
    ∀ q : Key,(transferList width row nextRow ind norm a)[q]?=
      (transferList width row nextRow ind norm b)[q]? :=
  transfer_perm width row nextRow ind norm a b (lookup_perm a b h)

def cycleList (w : Nat) (ind : Bool) (t : Table) : Table :=
  let f:=fullMask w
  let m:=midMask w
  transferList (3*w) f f ind (2*w:Int)
    (transferList (3*w) m f ind 0 (transferList (3*w) f m ind 0 t))

def stateList (w : Nat) (ind : Bool) : Nat → Table
  | 0 => initial
  | n+1 => cycleList w ind (stateList w ind n)

def terminalList (t : Table) : Score :=
  mergeAll (t.toList.map (fun (k,v)=>if k.2=0 then some v else none))

theorem terminal_congr (a b : Table) (h : ∀ q : Key,a[q]?=b[q]?) :
    terminalList a=terminalList b :=
  mergeAll_perm _ _ ((lookup_perm a b h).map _)

theorem cycle_congr (w : Nat) (ind : Bool) (a b : Table)
    (h : ∀ q : Key,a[q]?=b[q]?) :
    ∀ q : Key,(cycleList w ind a)[q]?=(cycleList w ind b)[q]? := by
  unfold cycleList
  apply transfer_congr
  apply transfer_congr
  exact transfer_congr _ _ _ _ _ _ _ h

/-- A complete certificate of equal normalized tables is a sufficient proof
    of stabilization for every future length, independent of hash layout. -/
theorem future_lookup (w : Nat) (ind : Bool) (b : Nat)
    (fix : same (stateList w ind b) (stateList w ind (b+1))=true) :
    ∀ n≥b, ∀ q : Key,(stateList w ind n)[q]?=(stateList w ind b)[q]? := by
  have hb := same_lookup _ _ fix
  have e : ∀ t : Nat, ∀ q : Key,(stateList w ind (b+t))[q]?=(stateList w ind b)[q]? := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro q
      rw [Nat.add_succ,stateList]
      have hbase := (hb q).symm
      change (cycleList w ind (stateList w ind b))[q]?=(stateList w ind b)[q]? at hbase
      exact (cycle_congr w ind _ _ ih q).trans hbase
  intro n hn q
  have hh : b+(n-b)=n := by omega
  simpa only [hh] using e (n-b) q

theorem future_terminal (w : Nat) (ind : Bool) (b : Nat)
    (fix : same (stateList w ind b) (stateList w ind (b+1))=true)
    (value : Score) (atBase : terminalList (stateList w ind b)=value) :
    ∀ n≥b,terminalList (stateList w ind n)=value := by
  intro n hn
  exact (terminal_congr _ _ (future_lookup w ind b fix n hn)).trans atBase

def replay (w : Nat) (ind : Bool) (b states count : Nat) : IO Unit := do
  let mut t := initial
  let mut old := initial
  let mut orig := initial
  for n in [1:b+2] do
    t := cycleList w ind t
    orig := cycle w ind orig
    unless same t orig do throw (IO.userError s!"old/new state mismatch at {w},{ind},{n}")
    IO.println s!"FORMAL_TRANSFER_REPLAY {w} {ind} {n} {t.size} {repr (terminalList t)}"
    unless terminalList t == terminal orig do throw (IO.userError "terminal mismatch")
    if n==b then old:=t
  unless same old t && t.size==states && terminalList t == some (2,count) do
    throw (IO.userError "fixed point certificate mismatch")
  let p:=t.toList.head!
  unless !same t (t.insert p.1 (p.2.1,p.2.2+1)) do
    throw (IO.userError "bad count accepted")
  IO.println s!"FORMAL_TRANSFER_REPLAY_PASS {w} {ind} {b} {count}"

#print axioms transfer_congr
#print axioms cycle_congr
#print axioms future_lookup
#print axioms future_terminal
end PerforatedGridProofStripReplay

def PerforatedGridProofStripReplay.replayAll : IO Unit := do
  PerforatedGridProofStripReplay.replay 1 true 4 10 18
  PerforatedGridProofStripReplay.replay 1 false 4 13 98
  PerforatedGridProofStripReplay.replay 2 true 5 55 128
  PerforatedGridProofStripReplay.replay 2 false 7 139 992
  PerforatedGridProofStripReplay.replay 3 true 7 325 1152
  PerforatedGridProofStripReplay.replay 3 false 9 1490 7098

end
