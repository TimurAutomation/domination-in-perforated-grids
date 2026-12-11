module

public import StripAggregate
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace PerforatedGridProofStripHistory
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripDP PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripAggregate PerforatedGridProofStripEdgeProof

structure Phase where
  width : Nat
  row : Nat
  next : Nat
  ind : Bool
  norm : Int
  deriving DecidableEq

abbrev Edge := Key × Int

def outgoing (ph : Phase) (p : Key) : List Edge :=
  edges ph.width ph.row ph.next ph.ind ph.norm p

def advance (ph : Phase) (a : Entry) : Plain :=
  contributions ph.width ph.row ph.next ph.ind ph.norm a

def rawApply : List Phase → Plain → Plain
  | [], t => t
  | ph::ps, t => rawApply ps (t.flatMap (advance ph))

theorem rawApply_append (ps qs : List Phase) (t : Plain) :
    rawApply (ps++qs) t=rawApply qs (rawApply ps t) := by
  induction ps generalizing t with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem rawApply_flatMap (ps : List Phase) (t : Plain) :
    rawApply ps t=t.flatMap (fun a=>rawApply ps [a]) := by
  induction ps generalizing t with
  | nil => simp [rawApply]
  | cons p ps ih =>
    rw [rawApply,ih,List.flatMap_assoc]
    apply List.flatMap_congr
    intro a ha
    rw [rawApply,ih]
    simp

def phases (w : Nat) (ind : Bool) : List Phase :=
  [⟨3*w,fullMask w,midMask w,ind,0⟩,
   ⟨3*w,midMask w,fullMask w,ind,0⟩,
   ⟨3*w,fullMask w,fullMask w,ind,(2*w:Int)⟩]

def schedule (w : Nat) (ind : Bool) : Nat → List Phase
  | 0 => []
  | n+1 => schedule w ind n ++ phases w ind

theorem rawRun_apply (w : Nat) (ind : Bool) (h : Nat) :
    rawRun w ind h=rawApply (schedule w ind h) start := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [rawRun,schedule,rawApply_append,←ih]
    rfl

/-- Enumerate actual sequences of edges, not just costs. -/
def walk : List Phase → Key → List (List Edge)
  | [], _ => [[]]
  | ph::ps, p => (outgoing ph p).flatMap (fun e=>(walk ps e.1).map (fun es=>e::es))

def valid : List Phase → Key → List Edge → Prop
  | [], _, es => es=[]
  | ph::ps,p,[] => False
  | ph::ps,p,e::es => e∈outgoing ph p ∧ valid ps e.1 es

theorem walk_mem (ps : List Phase) (p : Key) (es : List Edge) :
    es∈walk ps p ↔ valid ps p es := by
  induction ps generalizing p es with
  | nil => simp [walk,valid]
  | cons ph ps ih =>
    cases es with
    | nil => simp [walk,valid,List.mem_flatMap]
    | cons e es =>
      simp only [walk,valid,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨z,hz,x,hx,he⟩
        obtain ⟨rfl,rfl⟩:=List.cons.inj he
        exact ⟨hz,(ih _ _).mp hx⟩
      · rintro ⟨he,ht⟩
        exact ⟨e,he,es,(ih _ _).mpr ht,rfl⟩

def finish (a : Entry) (es : List Edge) : Entry :=
  es.foldl (fun a e=>(e.1,(a.2.1+e.2,a.2.2))) a

theorem finish_cons (a : Entry) (e : Edge) (es : List Edge) :
    finish a (e::es)=finish (e.1,(a.2.1+e.2,a.2.2)) es := rfl

theorem walk_apply (ps : List Phase) (a : Entry) :
    rawApply ps [a]=(walk ps a.1).map (finish a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons ph ps ih =>
    rw [rawApply]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [rawApply_flatMap]
    unfold advance contributions walk outgoing
    rw [List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro e he
    rw [ih,List.map_map]
    rfl

/-- Every path has exactly one entry per processed row. -/
theorem valid_length (ps : List Phase) (p : Key) (es : List Edge) (h:valid ps p es) :
    es.length=ps.length := by
  induction ps generalizing p es with
  | nil => simp [valid] at h; simp [h]
  | cons ph ps ih =>
    cases es with
    | nil => exact False.elim h
    | cons e es =>
      have z:=ih e.1 es h.2
      simp [z]

def choices (es : List Edge) : List Nat := es.map (fun e=>e.1.1)

theorem outgoing_choice_inj (ph : Phase) (p : Key) (a b : Edge)
    (ha:a∈outgoing ph p) (hb:b∈outgoing ph p) (eq:a.1.1=b.1.1) : a=b := by
  obtain ⟨q,c⟩:=a
  obtain ⟨r,d⟩:=b
  have ha':=(edges_exact ph.width ph.row ph.next ph.ind ph.norm p q c).mp ha
  have hb':=(edges_exact ph.width ph.row ph.next ph.ind ph.norm p r d).mp hb
  change q.1=r.1 at eq
  rw [eq,hb'.2] at ha'
  exact (Option.some.inj ha'.2).symm

/-- The chosen masks uniquely specify the entire state and cost history. -/
theorem valid_choice_inj (ps : List Phase) (p : Key) (a b : List Edge)
    (ha:valid ps p a) (hb:valid ps p b) (eq:choices a=choices b) : a=b := by
  induction ps generalizing p a b with
  | nil => exact ha.trans hb.symm
  | cons ph ps ih =>
    cases a with
    | nil => exact False.elim ha
    | cons a as =>
      cases b with
      | nil => exact False.elim hb
      | cons b bs =>
        obtain ⟨hd,tl⟩:=List.cons.inj eq
        have e:=outgoing_choice_inj ph p a b ha.1 hb.1 hd
        subst b
        rw [ih a.1 as bs ha.2 hb.2 tl]

theorem walk_nodup (ps : List Phase) (p : Key) : (walk ps p).Nodup := by
  induction ps generalizing p with
  | nil => simp [walk]
  | cons ph ps ih =>
    unfold walk
    rw [List.nodup_flatMap]
    constructor
    · intro a ha
      exact (ih a.1).map (fun _ _ h=>(List.cons.inj h).2)
    · have nd:(outgoing ph p).Nodup :=
        List.Nodup.of_map (fun e:Edge=>e.1.1) (edge_choice_nodup ph.width ph.row ph.next ph.ind ph.norm p)
      apply nd.imp
      intro a b neq es ha hb
      obtain ⟨as,has,he⟩:=List.mem_map.mp ha
      obtain ⟨bs,hbs,hf⟩:=List.mem_map.mp hb
      exact neq (List.cons.inj (he.trans hf.symm)).1

theorem finish_count (a : Entry) (es : List Edge) :
    (finish a es).2.2=a.2.2 := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact ih _

theorem finish_cost (a : Entry) (es : List Edge) :
    (finish a es).2.1=a.2.1+(es.map Prod.snd).sum := by
  induction es generalizing a with
  | nil => simp [finish]
  | cons e es ih =>
    rw [finish_cons,ih,List.map_cons,List.sum_cons]
    change (a.2.1+e.2)+(List.map Prod.snd es).sum = _
    omega

def initialEntry : Entry := ((0,0),(0,1))

theorem rawRun_histories (w : Nat) (ind : Bool) (h : Nat) :
    rawRun w ind h=(walk (schedule w ind h) (0,0)).map (finish initialEntry) := by
  rw [rawRun_apply]
  exact walk_apply _ _

def acceptedHistory (w : Nat) (ind : Bool) (h : Nat) : List (List Edge) :=
  (walk (schedule w ind h) (0,0)).filter (fun es=>(finish initialEntry es).1.2==0)

theorem accepted_nodup (w : Nat) (ind : Bool) (h : Nat) :
    (acceptedHistory w ind h).Nodup :=
  List.Nodup.filter _ (walk_nodup _ _)

theorem observe_histories (w : Nat) (ind : Bool) (h : Nat) :
    observe (run w ind h)=score ((acceptedHistory w ind h).map (fun es=>(es.map Prod.snd).sum)) := by
  rw [run_observe_exact,rawRun_histories]
  unfold acceptedHistory observe
  rw [List.map_map]
  generalize walk (schedule w ind h) (0,0)=l
  induction l with
  | nil => rfl
  | cons e es ih =>
    have c:=finish_cost initialEntry e
    have n:=finish_count initialEntry e
    change (finish initialEntry e).2.1=0+(e.map Prod.snd).sum at c
    change (finish initialEntry e).2.2=1 at n
    by_cases z:(finish initialEntry e).1.2=0
    · have eq : (finish initialEntry e).2=((e.map Prod.snd).sum,1) := Prod.ext (by simpa using c) n
      simp [mergeAll,score,z,eq,ih]
    · simp [mergeAll,score,z,ih,merge]

#print axioms walk_mem
#print axioms valid_choice_inj
#print axioms walk_nodup
#print axioms rawRun_histories
#print axioms observe_histories
end PerforatedGridProofStripHistory

end
