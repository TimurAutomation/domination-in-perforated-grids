module

public import StripPrecompute

@[expose] public section

namespace PerforatedGridProofStripBuckets
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripAggregate PerforatedGridProofStripTrie PerforatedGridProofStripPrecompute

def contribution (row next : Nat) (ind : Bool) (norm : Int) (o : Nat × Nat) (a : Entry) : Option Entry :=
  (edgeOpt row next ind norm a.1 o).map (fun e=>(e.1,(a.2.1+e.2,a.2.2)))

/-- Process all predecessors for one selected row mask, then compress only that bucket. -/
def bucket (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) (o : Nat × Nat) : Plain :=
  pack W (t.filterMap (contribution row next ind norm o))

def groupedStep (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) : Plain :=
  (opts W row ind).flatMap (bucket W row next ind norm t)

theorem optContribution_eq (row next : Nat) (ind : Bool) (norm : Int) (os : List (Nat × Nat)) (a : Entry) :
    optContribution row next ind norm os a = os.filterMap (fun o=>contribution row next ind norm o a) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    unfold optContribution contribution at *
    cases e:edgeOpt row next ind norm a.1 o <;> simp [e,ih]

/-- Reorder a rectangular enumeration with optional entries. No loss or duplication. -/
theorem transpose_perm {α β γ : Type} (as : List α) (bs : List β) (f : α→β→Option γ) :
    (as.flatMap (fun a=>bs.filterMap (f a))).Perm
      (bs.flatMap (fun b=>as.filterMap (fun a=>f a b))) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons]
    apply List.Perm.trans (List.Perm.append_left _ ih)
    clear ih
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons]
      have p : (bs.filterMap (f a) ++
          ((as.filterMap (fun a=>f a b)) ++ bs.flatMap (fun b=>as.filterMap (fun a=>f a b)))).Perm
          ((as.filterMap (fun a=>f a b)) ++
           (bs.filterMap (f a) ++ bs.flatMap (fun b=>as.filterMap (fun a=>f a b)))) := by
        rw [←List.append_assoc,←List.append_assoc]
        exact (List.perm_append_comm).append_right _
      cases e:f a b <;> simp only [List.filterMap_cons,e,List.cons_append]
      · exact p.trans (List.Perm.append_left _ ih)
      · exact List.Perm.cons _ (p.trans (List.Perm.append_left _ ih))

theorem grouped_get (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) (q : Key) :
    get (groupedStep W row next ind norm t) q=get (optStep W row next ind norm t) q := by
  unfold groupedStep optStep
  rw [pack_get]
  have p : (t.flatMap (optContribution row next ind norm (opts W row ind))).Perm
      ((opts W row ind).flatMap (fun o=>t.filterMap (contribution row next ind norm o))) := by
    rw [show t.flatMap (optContribution row next ind norm (opts W row ind)) =
      t.flatMap (fun a=>(opts W row ind).filterMap (fun o=>contribution row next ind norm o a)) from
        List.flatMap_congr (fun a _=>optContribution_eq _ _ _ _ _ _)]
    exact transpose_perm t (opts W row ind) (fun a o=>contribution row next ind norm o a)
  have eq : get (t.flatMap (optContribution row next ind norm (opts W row ind))) q = get ((opts W row ind).flatMap (fun o=>t.filterMap (contribution row next ind norm o))) q := scoresAt_perm _ _ p q
  rw [eq]
  generalize opts W row ind = os
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [List.flatMap_cons,get_append,ih,bucket,pack_get]

theorem grouped_congr (W row next : Nat) (ind : Bool) (norm : Int) (a b : Plain)
    (eq : ∀ q : Key,get a q=get b q) :
    ∀ q : Key,get (groupedStep W row next ind norm a) q=get (step W row next ind norm b) q := by
  intro q
  rw [grouped_get,optStep_eq]
  exact fastStep_congr _ _ _ _ _ _ _ eq q

def groupedCycle (w : Nat) (ind : Bool) (t : Plain) : Plain :=
  let f:=fullMask w
  let m:=midMask w
  groupedStep (3*w) f f ind (2*w:Int) (groupedStep (3*w) m f ind 0 (groupedStep (3*w) f m ind 0 t))

def groupedRun (w : Nat) (ind : Bool) : Nat→Plain
  | 0=>start
  | n+1=>groupedCycle w ind (groupedRun w ind n)

theorem groupedRun_get (w : Nat) (ind : Bool) (h : Nat) :
    ∀ q : Key,get (groupedRun w ind h) q=get (run w ind h) q := by
  induction h with
  | zero => intro q; rfl
  | succ h ih =>
    rw [groupedRun,run]
    unfold groupedCycle PerforatedGridProofStripEnum.cycle
    apply grouped_congr
    apply grouped_congr
    exact grouped_congr _ _ _ _ _ _ _ ih

theorem groupedRun_exact (w : Nat) (ind : Bool) (h : Nat) :
    observe (groupedRun w ind h)=observe (run w ind h) :=
  observe_get_eq _ _ (groupedRun_get w ind h)

theorem groupedFuture (w : Nat) (ind : Bool) (b : Nat)
    (fix : groupedRun w ind b=groupedRun w ind (b+1))
    (s : Score) (v:observe (groupedRun w ind b)=s) :
    ∀ h≥b,observe (run w ind h)=s := by
  intro h hh
  rw [←groupedRun_exact]
  exact (terminal_stabilization (groupedCycle w ind) (groupedRun w ind) observe b
    (fun _=>rfl) fix.symm h hh).trans v

#print axioms grouped_get
#print axioms groupedRun_exact
#print axioms groupedFuture
end PerforatedGridProofStripBuckets

end
