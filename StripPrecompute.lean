module

public import StripTrie

@[expose] public section

namespace PerforatedGridProofStripPrecompute
open PerforatedGridProofStrip PerforatedGridProofStripDP PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripAggregate PerforatedGridProofStripTrie

def allowed (row : Nat) (ind : Bool) (cur : Nat) : Bool :=
  cur &&& row == cur && (!ind || cur &&& (cur <<< 1) == 0)

def opts (W row : Nat) (ind : Bool) : List (Nat × Nat) :=
  ((List.range (2^W)).filter (allowed row ind)).map (fun c=>(c,countBits W c))

def edgeOpt (row next : Nat) (ind : Bool) (norm : Int) (p : Key) (o : Nat × Nat) : Option (Key × Int) :=
  let cur:=o.1
  if p.2 &&& cur == p.2 && (!ind || p.1 &&& cur == 0) then
    let u:=PerforatedGridProofStripBits.unmetMask row p.1 cur
    if u &&& next == u then some ((cur,u),(o.2:Int)-norm) else none
  else none

theorem opts_edges (W row next : Nat) (ind : Bool) (norm : Int) (p : Key) :
    (opts W row ind).filterMap (edgeOpt row next ind norm p)=edges W row next ind norm p := by
  unfold opts edges
  rw [List.filterMap_map,List.filterMap_filter]
  apply List.filterMap_congr
  intro cur hc
  simp only [Function.comp_def,edgeOpt,allowed]
  generalize a : (cur &&& row == cur) = A
  generalize b : (!ind || cur &&& (cur <<< 1) == 0) = B
  generalize c : (p.2 &&& cur == p.2) = C
  generalize d : (!ind || p.1 &&& cur == 0) = D
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

def optContribution (row next : Nat) (ind : Bool) (norm : Int) (options : List (Nat × Nat)) (a : Entry) : Plain :=
  ((options.filterMap (edgeOpt row next ind norm a.1))).map (fun e=>(e.1,(a.2.1+e.2,a.2.2)))

def optStep (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) : Plain :=
  let os:=opts W row ind
  pack W (t.flatMap (optContribution row next ind norm os))

theorem optStep_eq (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) :
    optStep W row next ind norm t=fastStep W row next ind norm t := by
  unfold optStep fastStep expand
  dsimp only
  congr 1
  apply List.flatMap_congr
  intro a ha
  unfold optContribution contributions
  rw [opts_edges]

def optCycle (w : Nat) (ind : Bool) (t : Plain) : Plain :=
  let f:=fullMask w
  let m:=midMask w
  optStep (3*w) f f ind (2*w:Int) (optStep (3*w) m f ind 0 (optStep (3*w) f m ind 0 t))

theorem optCycle_eq (w : Nat) (ind : Bool) (t : Plain) :
    optCycle w ind t=fastCycle w ind t := by simp [optCycle,fastCycle,optStep_eq]

def optRun (w : Nat) (ind : Bool) : Nat→Plain
  | 0=>start
  | n+1=>optCycle w ind (optRun w ind n)

theorem optRun_eq (w : Nat) (ind : Bool) (h : Nat) : optRun w ind h=fastRun w ind h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [optRun,fastRun,ih,optCycle_eq]

theorem optRun_exact (w : Nat) (ind : Bool) (h : Nat) :
    observe (optRun w ind h)=observe (run w ind h) := by
  rw [optRun_eq,fastRun_exact]

theorem optFuture (w : Nat) (ind : Bool) (b : Nat)
    (fix : optRun w ind b=optRun w ind (b+1))
    (s : Score) (v:observe (optRun w ind b)=s) :
    ∀ h≥b,observe (run w ind h)=s := by
  rw [optRun_eq,optRun_eq] at fix
  rw [optRun_eq] at v
  exact PerforatedGridProofStripTrie.future w ind b fix s v

#print axioms opts_edges
#print axioms optRun_exact
#print axioms optFuture
end PerforatedGridProofStripPrecompute

end
