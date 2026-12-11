module

public import StripResults

@[expose] public section

namespace PerforatedGridProofStripTrie
open PerforatedGridProofStrip PerforatedGridProofStripDP PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripAggregate PerforatedGridProofStripPlain

/-- Sparse binary radix tree; leaves use the existing exact merge.
    Routing need not be injective for correctness. -/
inductive Trie where
  | empty
  | leaf (xs : Plain)
  | fork (left right : Trie)
  deriving Inhabited

def flatten : Trie → Plain
  | .empty => []
  | .leaf xs => xs
  | .fork l r => flatten l ++ flatten r

def insert : Nat → Nat → Trie → Entry → Trie
  | 0, _, t, a => .leaf (add (flatten t) a)
  | n+1, code, t, a =>
    let (l,r) := match t with
      | .fork l r => (l,r)
      | _ => (t,.empty)
    if code%2=0 then .fork (insert n (code/2) l a) r
    else .fork l (insert n (code/2) r a)

theorem get_insert (n code : Nat) (t : Trie) (a : Entry) (q : Key) :
    get (flatten (insert n code t a)) q =
      if a.1=q then merge (get (flatten t) q) (some a.2) else get (flatten t) q := by
  induction n generalizing code t with
  | zero => exact add_get _ _ _
  | succ n ih =>
    cases t <;> by_cases h:code%2=0 <;>
      simp only [insert,h,ite_true,ite_false,flatten,get_append,ih] <;>
      by_cases e:a.1=q <;>
      simp only [e,ite_true,ite_false,merge_none] <;>
      try rfl
    all_goals
      first
      | change merge _ none = _
        rw [merge_none]
      | rw [merge_assoc,merge_comm (some a.2),←merge_assoc]
      | rw [merge_assoc]
      | simp [merge_none,merge_comm]

def code (W : Nat) (k : Key) : Nat := k.1+2^W*k.2

def pushTrie (W : Nat) (t : Trie) (a : Entry) : Trie :=
  insert (2*W) (code W a.1) t a

theorem fold_get (W : Nat) (xs : Plain) (t : Trie) (q : Key) :
    get (flatten (xs.foldl (pushTrie W) t)) q=merge (get (flatten t) q) (get xs q) := by
  induction xs generalizing t with
  | nil => exact (merge_none _).symm
  | cons a xs ih =>
    rw [List.foldl_cons,ih,pushTrie,get_insert,get_cons]
    by_cases h:a.1=q <;> simp [h,merge_assoc]

def pack (W : Nat) (xs : Plain) : Plain :=
  flatten (xs.foldl (pushTrie W) .empty)

theorem pack_get (W : Nat) (xs : Plain) (q : Key) : get (pack W xs) q=get xs q := by
  unfold pack
  rw [fold_get]
  rfl

def fastStep (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) : Plain :=
  pack W (expand W row next ind norm t)

theorem step_get (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) (q : Key) :
    get (fastStep W row next ind norm t) q=get (step W row next ind norm t) q := by
  unfold fastStep
  rw [pack_get]
  exact (compress_get _ _).symm

theorem compress_perm_of_get (a b : Plain) (eq : ∀ q : Key,get a q=get b q) :
    (compress a).Perm (compress b) := by
  apply distinct_get_perm
  · exact distinct_fold _ [] (by simp [compress,distinct])
  · exact distinct_fold _ [] (by simp [compress,distinct])
  · intro q
    rw [compress_get,compress_get,eq]

theorem fastStep_congr (W row next : Nat) (ind : Bool) (norm : Int) (a b : Plain)
    (eq : ∀ q : Key,get a q=get b q) :
    ∀ q : Key,get (fastStep W row next ind norm a) q=get (step W row next ind norm b) q := by
  intro q
  rw [step_get]
  change get (compress (expand W row next ind norm a)) q=
    get (compress (expand W row next ind norm b)) q
  rw [compress_get,compress_get,←expand_compress W row next ind norm a q,
    ←expand_compress W row next ind norm b q]
  exact scoresAt_perm _ _ ((compress_perm_of_get a b eq).flatMap (fun _ _=>List.Perm.refl _)) q

def fastCycle (w : Nat) (ind : Bool) (t : Plain) : Plain :=
  let f:=fullMask w
  let m:=midMask w
  fastStep (3*w) f f ind (2*w:Int) (fastStep (3*w) m f ind 0 (fastStep (3*w) f m ind 0 t))

def fastRun (w : Nat) (ind : Bool) : Nat→Plain
  | 0=>start
  | n+1=>fastCycle w ind (fastRun w ind n)

theorem fastRun_get (w : Nat) (ind : Bool) (h : Nat) :
    ∀ q : Key,get (fastRun w ind h) q=get (run w ind h) q := by
  induction h with
  | zero => intro q; rfl
  | succ h ih =>
    rw [fastRun,run]
    unfold fastCycle PerforatedGridProofStripEnum.cycle
    apply fastStep_congr
    apply fastStep_congr
    exact fastStep_congr _ _ _ _ _ _ _ ih

theorem observe_get_eq (a b : Plain) (eq : ∀ q : Key,get a q=get b q) :
    observe a=observe b := by
  have p:=compress_perm_of_get a b eq
  rw [←observe_compress a,←observe_compress b]
  exact mergeAll_perm _ _ (p.map _)

theorem fastRun_exact (w : Nat) (ind : Bool) (h : Nat) :
    observe (fastRun w ind h)=observe (run w ind h) :=
  observe_get_eq _ _ (fastRun_get w ind h)

theorem future (w : Nat) (ind : Bool) (b : Nat)
    (fix : fastRun w ind b=fastRun w ind (b+1))
    (s : Score) (v:observe (fastRun w ind b)=s) :
    ∀ h≥b,observe (run w ind h)=s := by
  intro h hh
  rw [←fastRun_exact]
  exact (terminal_stabilization (fastCycle w ind) (fastRun w ind) observe b
    (fun _=>rfl) fix.symm h hh).trans v

#print axioms get_insert
#print axioms fastRun_exact
#print axioms future
end PerforatedGridProofStripTrie

end
