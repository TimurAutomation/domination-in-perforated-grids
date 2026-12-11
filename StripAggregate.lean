module

public import StripEdgeProof

@[expose] public section

namespace PerforatedGridProofStripAggregate
open PerforatedGridProofStrip PerforatedGridProofStripDP PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum

theorem mergeAll_append (a b : List Score) :
    mergeAll (a++b)=merge (mergeAll a) (mergeAll b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,mergeAll,ih,merge_assoc]

theorem get_append (a b : Plain) (q : Key) :
    get (a++b) q=merge (get a q) (get b q) := by
  simp only [PerforatedGridProofStripEnum.get,scoresAt,List.filter_append,List.map_append,mergeAll_append]

def expand (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) : Plain :=
  t.flatMap (contributions W row next ind norm)

def edgeScores (es : List (Key × Int)) (q : Key) (s : Score) : Score :=
  mergeAll ((es.filter (fun e=>e.1==q)).map (fun e=>shift e.2 s))

theorem edgeScores_cons (e : Key × Int) (es : List (Key × Int)) (q : Key) (s : Score) :
    edgeScores (e::es) q s=if e.1=q then merge (shift e.2 s) (edgeScores es q s) else edgeScores es q s := by
  by_cases h:e.1=q <;> simp [edgeScores,h,mergeAll]

theorem edgeScores_merge (es : List (Key × Int)) (q : Key) (a b : Score) :
    edgeScores es q (merge a b)=merge (edgeScores es q a) (edgeScores es q b) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h:e.1=q
    · simp only [edgeScores_cons,h,ite_true,shift_merge,ih]
      rw [merge_assoc,←merge_assoc (shift e.2 b),merge_comm (shift e.2 b) (edgeScores es q a),
        merge_assoc (edgeScores es q a),←merge_assoc]
    · simp only [edgeScores_cons,h,if_false]
      exact ih

theorem contribution_scores (W row next : Nat) (ind : Bool) (norm : Int) (a : Entry) (q : Key) :
    get (contributions W row next ind norm a) q =
      edgeScores (edges W row next ind norm a.1) q (some a.2) := by
  unfold contributions PerforatedGridProofStripEnum.get scoresAt edgeScores
  induction edges W row next ind norm a.1 with
  | nil => rfl
  | cons e es ih =>
    by_cases h:e.1=q
    · simp [h,mergeAll,shift,ih]
    · simp [h,ih]

theorem expand_cons (W row next : Nat) (ind : Bool) (norm : Int) (a : Entry) (t : Plain) (q : Key) :
    get (expand W row next ind norm (a::t)) q =
      merge (edgeScores (edges W row next ind norm a.1) q (some a.2))
        (get (expand W row next ind norm t) q) := by
  unfold expand
  rw [List.flatMap_cons,get_append,contribution_scores]

theorem expand_add (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) (a : Entry) (q : Key) :
    get (expand W row next ind norm (add t a)) q =
      merge (get (expand W row next ind norm t) q)
        (edgeScores (edges W row next ind norm a.1) q (some a.2)) := by
  induction t with
  | nil =>
    rw [add,expand_cons]
    change merge _ none=merge none _
    rw [merge_none]
    rfl
  | cons b bs ih =>
    unfold add
    by_cases h:a.1=b.1
    · rw [if_pos h]
      obtain ⟨v,hv⟩:=merge_some_nonempty (some b.2) a.2
      rw [hv,expand_cons,expand_cons]
      simp only [h]
      rw [←hv,edgeScores_merge,merge_assoc,
        merge_comm (edgeScores (edges W row next ind norm b.1) q (some a.2)) (get (expand W row next ind norm bs) q),
        ←merge_assoc]
    · rw [if_neg h,expand_cons,expand_cons,ih,merge_assoc]

theorem expand_fold (W row next : Nat) (ind : Bool) (norm : Int) (xs t : Plain) (q : Key) :
    get (expand W row next ind norm (xs.foldl add t)) q =
      merge (get (expand W row next ind norm t) q) (get (expand W row next ind norm xs) q) := by
  induction xs generalizing t with
  | nil => simp only [List.foldl_nil]; exact (merge_none _).symm
  | cons a xs ih =>
    rw [List.foldl_cons,ih,expand_add,expand_cons,merge_assoc]

def compress (t : Plain) : Plain := t.foldl add []

theorem compress_get (t : Plain) (q : Key) : get (compress t) q=get t q := by
  unfold compress
  rw [fold_add_get]
  rfl

theorem expand_compress (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) (q : Key) :
    get (expand W row next ind norm (compress t)) q =
      get (expand W row next ind norm t) q := by
  unfold compress
  rw [expand_fold]
  rfl

theorem step_compress_perm (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) :
    (step W row next ind norm (compress t)).Perm (compress (expand W row next ind norm t)) := by
  apply PerforatedGridProofStripPlain.distinct_get_perm
  · exact PerforatedGridProofStripPlain.step_distinct _ _ _ _ _ _
  · exact PerforatedGridProofStripPlain.distinct_fold _ [] (by simp [PerforatedGridProofStripPlain.distinct])
  · intro q
    change get (compress (expand W row next ind norm (compress t))) q =
      get (compress (expand W row next ind norm t)) q
    rw [compress_get,compress_get,expand_compress]

theorem observe_cons (a : Entry) (t : Plain) :
    observe (a::t)=merge (if a.1.2=0 then some a.2 else none) (observe t) := rfl

theorem observe_add (a : Entry) (t : Plain) :
    observe (add t a)=merge (observe t) (if a.1.2=0 then some a.2 else none) := by
  induction t with
  | nil => rw [add,observe_cons]; exact merge_comm _ _
  | cons b bs ih =>
    unfold add
    by_cases h:a.1=b.1
    · rw [if_pos h]
      obtain ⟨v,hv⟩:=merge_some_nonempty (some b.2) a.2
      rw [hv,observe_cons,observe_cons,h]
      by_cases z:b.1.2=0
      · simp only [z,if_true]
        rw [←hv,merge_assoc,merge_comm (some a.2) (observe bs),←merge_assoc]
      · simp [z,merge_none]
    · rw [if_neg h,observe_cons,observe_cons,ih,merge_assoc]

theorem observe_fold (xs t : Plain) :
    observe (xs.foldl add t)=merge (observe t) (observe xs) := by
  induction xs generalizing t with
  | nil => exact (merge_none _).symm
  | cons a xs ih =>
    rw [List.foldl_cons,ih,observe_add,observe_cons,merge_assoc]

theorem observe_compress (t : Plain) : observe (compress t)=observe t := by
  unfold compress
  rw [observe_fold]
  rfl

def rawCycle (w : Nat) (ind : Bool) (t : Plain) : Plain :=
  expand (3*w) (fullMask w) (fullMask w) ind (2*w:Int)
    (expand (3*w) (midMask w) (fullMask w) ind 0
      (expand (3*w) (fullMask w) (midMask w) ind 0 t))

def rawRun (w : Nat) (ind : Bool) : Nat→Plain
  | 0 => start
  | n+1 => rawCycle w ind (rawRun w ind n)

theorem cycle_compress_perm (w : Nat) (ind : Bool) (t : Plain) :
    (PerforatedGridProofStripEnum.cycle w ind (compress t)).Perm (compress (rawCycle w ind t)) := by
  unfold PerforatedGridProofStripEnum.cycle rawCycle
  have p:=step_compress_perm (3*w) (fullMask w) (midMask w) ind 0 t
  have p2:=step_compress_perm (3*w) (midMask w) (fullMask w) ind 0
    (expand (3*w) (fullMask w) (midMask w) ind 0 t)
  have p3:=step_compress_perm (3*w) (fullMask w) (fullMask w) ind (2*w:Int)
    (expand (3*w) (midMask w) (fullMask w) ind 0 (expand (3*w) (fullMask w) (midMask w) ind 0 t))
  have liftStep (W row next : Nat) (norm : Int) (a b : Plain) (p:a.Perm b) :
      (step W row next ind norm a).Perm (step W row next ind norm b) := by
    apply PerforatedGridProofStripPlain.distinct_get_perm
    · exact PerforatedGridProofStripPlain.step_distinct _ _ _ _ _ _
    · exact PerforatedGridProofStripPlain.step_distinct _ _ _ _ _ _
    · intro q
      change get (compress (expand W row next ind norm a)) q =
        get (compress (expand W row next ind norm b)) q
      rw [compress_get,compress_get]
      exact scoresAt_perm _ _ (p.flatMap (fun _ _=>List.Perm.refl _)) q
  exact (liftStep _ _ _ _ _ _ (liftStep _ _ _ _ _ _ p)).trans ((liftStep _ _ _ _ _ _ p2).trans p3)

theorem run_compress_perm (w : Nat) (ind : Bool) (h : Nat) :
    (run w ind h).Perm (compress (rawRun w ind h)) := by
  induction h with
  | zero => rfl
  | succ n ih =>
    rw [run,rawRun]
    have eq : ∀ q : Key,get (run w ind n) q=get (compress (rawRun w ind n)) q := by
      intro q
      exact scoresAt_perm _ _ ih q
    have p : (PerforatedGridProofStripEnum.cycle w ind (run w ind n)).Perm
        (PerforatedGridProofStripEnum.cycle w ind (compress (rawRun w ind n))) := by
      apply PerforatedGridProofStripPlain.distinct_get_perm
      · exact PerforatedGridProofStripPlain.cycle_distinct _ _ _
      · exact PerforatedGridProofStripPlain.cycle_distinct _ _ _
      · exact PerforatedGridProofStripPlain.cycle_congr _ _ _ _ (PerforatedGridProofStripPlain.run_distinct _ _ _)
          (PerforatedGridProofStripPlain.distinct_fold _ [] (by simp [PerforatedGridProofStripPlain.distinct])) eq
    exact p.trans (cycle_compress_perm _ _ _)

/-- Compressed exact evaluator agrees with explicit enumeration of all paths,
    with all repeated equal-cost records retained as distinct paths. -/
theorem run_observe_exact (w : Nat) (ind : Bool) (h : Nat) :
    observe (run w ind h)=observe (rawRun w ind h) := by
  unfold observe
  have p:=run_compress_perm w ind h
  have e:=mergeAll_perm _ _ (p.map (fun (k,v)=>if k.2=0 then some v else none))
  exact e.trans (observe_compress (rawRun w ind h))

#print axioms expand_add
#print axioms step_compress_perm
#print axioms run_observe_exact
end PerforatedGridProofStripAggregate

end
