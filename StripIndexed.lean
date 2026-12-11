module

public import StripBuckets
public import Init.Data.List.Sort.Lemmas

@[expose] public section

namespace PerforatedGridProofStripIndexed
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripAggregate PerforatedGridProofStripTrie PerforatedGridProofStripPrecompute PerforatedGridProofStripBuckets

abbrev Groups := List (Nat × Plain)

def flattenGroups (gs : Groups) : Plain := gs.flatMap Prod.snd

def good (gs : Groups) : Bool :=
  gs.all (fun g=>g.2.all (fun a=>a.1.2==g.1))

def ordered (W : Nat) (t : Plain) : Plain :=
  t.mergeSort (fun a b=>code W a.1≤code W b.1)

theorem ordered_perm (W : Nat) (a b : Plain) (eq:ordered W a=ordered W b) :
    a.Perm b := by
  have x:=List.mergeSort_perm a (fun a b:Entry=>decide (code W a.1≤code W b.1))
  have y:=List.mergeSort_perm b (fun a b:Entry=>decide (code W a.1≤code W b.1))
  change (ordered W a).Perm a at x
  change (ordered W b).Perm b at y
  exact x.symm.trans (eq ▸ y)

def groupPart (row next : Nat) (ind : Bool) (norm : Int) (o : Nat × Nat)
    (g : Nat × Plain) : Plain :=
  if g.1 &&& o.1 == g.1 then g.2.filterMap (contribution row next ind norm o) else []

theorem groupPart_exact (row next : Nat) (ind : Bool) (norm : Int) (o : Nat × Nat)
    (g : Nat × Plain) (h : g.2.all (fun a=>a.1.2==g.1)=true) :
    groupPart row next ind norm o g = g.2.filterMap (contribution row next ind norm o) := by
  unfold groupPart
  by_cases e:g.1 &&& o.1=g.1
  · simp [e]
  · simp only [beq_eq_false_iff_ne.mpr e, Bool.false_eq_true, ite_false]
    symm
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    have key : a.1.2=g.1 := by simpa using List.all_eq_true.mp h a ha
    unfold contribution edgeOpt
    simp [key,e]

def indexedBucket (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups)
    (o : Nat × Nat) : Plain :=
  pack W (gs.flatMap (groupPart row next ind norm o))

theorem indexedBucket_exact (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups)
    (o : Nat × Nat) (h:good gs=true) :
    indexedBucket W row next ind norm gs o =
      bucket W row next ind norm (flattenGroups gs) o := by
  unfold indexedBucket bucket flattenGroups
  congr 1
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [good,List.all_cons,Bool.and_eq_true] at h
    simp only [List.flatMap_cons,List.filterMap_append,groupPart_exact _ _ _ _ _ _ h.1,ih h.2]

def indexedStep (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups) : Plain :=
  (opts W row ind).flatMap (indexedBucket W row next ind norm gs)

theorem indexed_exact (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups)
    (h:good gs=true) :
    indexedStep W row next ind norm gs=groupedStep W row next ind norm (flattenGroups gs) := by
  unfold indexedStep groupedStep
  apply List.flatMap_congr
  intro o ho
  exact indexedBucket_exact _ _ _ _ _ _ _ h

theorem perm_get (a b : Plain) (p:a.Perm b) (q:Key) : get a q=get b q :=
  scoresAt_perm _ _ p q

theorem indexed_get (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups) (t : Plain)
    (h:good gs=true) (p:(flattenGroups gs).Perm t) (q:Key) :
    get (indexedStep W row next ind norm gs) q=get (step W row next ind norm t) q := by
  rw [indexed_exact _ _ _ _ _ _ h]
  exact grouped_congr _ _ _ _ _ _ _ (perm_get _ _ p) q

theorem step_any (W row next : Nat) (ind : Bool) (norm : Int) (a b : Plain)
    (eq:∀ q:Key,get a q=get b q) (q:Key) :
    get (step W row next ind norm a) q=get (step W row next ind norm b) q := by
  rw [←step_get]
  exact fastStep_congr _ _ _ _ _ _ _ eq q

theorem step_chain (W row next : Nat) (ind : Bool) (norm : Int) (a b c : Plain)
    (eq:∀ q:Key,get a q=get b q)
    (cert:∀ q:Key,get (step W row next ind norm b) q=get c q) :
    ∀ q:Key,get (step W row next ind norm a) q=get c q :=
  fun q=>(step_any _ _ _ _ _ _ _ eq q).trans (cert q)

theorem cycle_any (w : Nat) (ind : Bool) (a b : Plain)
    (eq:∀ q:Key,get a q=get b q) :
    ∀ q:Key,get (PerforatedGridProofStripEnum.cycle w ind a) q=get (PerforatedGridProofStripEnum.cycle w ind b) q := by
  unfold PerforatedGridProofStripEnum.cycle
  apply step_any
  apply step_any
  exact step_any _ _ _ _ _ _ _ eq

theorem future_get (w : Nat) (ind : Bool) (b : Nat)
    (fix:∀ q:Key,get (run w ind b) q=get (run w ind (b+1)) q)
    (s:Score) (v:observe (run w ind b)=s) :
    ∀ h≥b,observe (run w ind h)=s := by
  have tail : ∀ j:Nat,∀ q:Key,get (run w ind (b+j)) q=get (run w ind b) q := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro q
      rw [Nat.add_succ,run]
      exact (cycle_any w ind _ _ ih q).trans (fix q).symm
  intro h hh
  have e:b+(h-b)=h := by omega
  exact (observe_get_eq _ _ (fun q=>by simpa only [e] using tail (h-b) q)).trans v

/-- Each selected-mask bucket has only a few possible pending masks.
Use the exact list merge inside a bucket, avoiding a depth-2W tree. -/
def compactBucket (row next : Nat) (ind : Bool) (norm : Int) (gs : Groups)
    (o : Nat × Nat) : Plain :=
  compress (gs.flatMap (groupPart row next ind norm o))

def compactStep (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups) : Plain :=
  (opts W row ind).flatMap (compactBucket row next ind norm gs)

theorem compact_get (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups) (q:Key) :
    get (compactStep W row next ind norm gs) q=get (indexedStep W row next ind norm gs) q := by
  unfold compactStep indexedStep
  generalize opts W row ind = os
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [List.flatMap_cons,get_append,compactBucket,indexedBucket,compress_get,pack_get,ih]

theorem compact_exact (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups) (t:Plain)
    (h:good gs=true) (p:(flattenGroups gs).Perm t) (q:Key) :
    get (compactStep W row next ind norm gs) q=get (step W row next ind norm t) q :=
  (compact_get _ _ _ _ _ _ q).trans (indexed_get _ _ _ _ _ _ _ h p q)

theorem pack_eq_get (W : Nat) (a b : Plain) (eq:pack W a=pack W b) (q:Key) :
    get a q=get b q := by
  rw [←pack_get W a q,←pack_get W b q,eq]

theorem compact_exact_pack (W row next : Nat) (ind : Bool) (norm : Int) (gs : Groups) (t:Plain)
    (h:good gs=true) (p:pack W (flattenGroups gs)=pack W t) (q:Key) :
    get (compactStep W row next ind norm gs) q=get (step W row next ind norm t) q := by
  rw [compact_get,indexed_exact _ _ _ _ _ _ h]
  exact grouped_congr _ _ _ _ _ _ _ (pack_eq_get W _ _ p) q

#print axioms indexed_get
#print axioms future_get
#print axioms compact_exact
#print axioms compact_exact_pack
end PerforatedGridProofStripIndexed

end
