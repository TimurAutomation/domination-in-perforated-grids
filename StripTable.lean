module

public import StripEncoding
public import Std.Data.HashMap.Lemmas

@[expose] public section

namespace PerforatedGridProofStripTable
open PerforatedGridProofStrip PerforatedGridProofStripDP PerforatedGridProofStripRows PerforatedGridProofStripBits

theorem merge_comm (a b : Score) : merge a b=merge b a := by
  cases a with
  | none => cases b <;> rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      rcases a with ⟨x,n⟩
      rcases b with ⟨y,m⟩
      by_cases xy:x<y <;> by_cases yx:y<x <;>
        simp [merge,xy,yx,Prod.mk.injEq,Nat.add_comm] <;> omega

theorem mergeAll_perm (xs ys : List Score) (p : xs.Perm ys) :
    mergeAll xs=mergeAll ys := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [mergeAll,ih]
  | swap x y xs =>
    simp only [mergeAll,←merge_assoc]
    rw [merge_comm x y]
  | trans p q ihp ihq => exact ihp.trans ihq

abbrev Entry := Key × Val

def push (t : Table) (a : Entry) : Table :=
  match merge t[a.1]? (some a.2) with
  | none => t
  | some v => t.insert a.1 v

theorem merge_some_nonempty (a : Score) (b : Val) :
    ∃ v,merge a (some b)=some v := by
  cases a with
  | none => exact ⟨b,rfl⟩
  | some a =>
    rcases a with ⟨x,n⟩
    rcases b with ⟨y,m⟩
    by_cases xy:x<y <;> by_cases yx:y<x <;> simp [merge,xy,yx]

theorem push_lookup (t : Table) (a : Entry) (q : Key) :
    (push t a)[q]?=if a.1=q then merge t[q]? (some a.2) else t[q]? := by
  obtain ⟨v,hv⟩:=merge_some_nonempty t[a.1]? a.2
  unfold push
  rw [hv]
  rw [Std.HashMap.getElem?_insert]
  by_cases he:a.1=q
  · simp [he] at hv ⊢
    exact hv.symm
  · simp [he]

def scoresAt (xs : List Entry) (q : Key) : List Score :=
  (xs.filter (fun a=>a.1==q)).map (fun a=>some a.2)

theorem fold_lookup (xs : List Entry) (t : Table) (q : Key) :
    (xs.foldl push t)[q]?=merge t[q]? (mergeAll (scoresAt xs q)) := by
  induction xs generalizing t with
  | nil => simp [scoresAt,mergeAll,merge_none]
  | cons a xs ih =>
    rw [List.foldl_cons,ih,push_lookup]
    by_cases h:a.1=q
    · simp [scoresAt,h,mergeAll,merge_assoc]
    · simp [scoresAt,h]

def edges (width row nextRow : Nat) (ind : Bool) (norm : Int) (p : Key) : List (Key × Int) :=
  (List.range (2^width)).filterMap (fun cur=>
    if cur &&& row == cur && (!ind || cur &&& (cur<<<1) == 0) &&
       p.2 &&& cur == p.2 && (!ind || p.1 &&& cur == 0) then
      let unmet:=unmetMask row p.1 cur
      if unmet &&& nextRow == unmet then
        some ((cur,unmet),(countBits width cur:Int)-norm)
      else none
    else none)

def contributions (width row nextRow : Nat) (ind : Bool) (norm : Int) (a : Entry) : List Entry :=
  (edges width row nextRow ind norm a.1).map (fun e=>(e.1,(a.2.1+e.2,a.2.2)))

def transferList (width row nextRow : Nat) (ind : Bool) (norm : Int) (t : Table) : Table :=
  (t.toList.flatMap (contributions width row nextRow ind norm)).foldl push {}

theorem transfer_lookup (width row nextRow : Nat) (ind : Bool) (norm : Int) (t : Table) (q : Key) :
    (transferList width row nextRow ind norm t)[q]? =
      mergeAll (scoresAt (t.toList.flatMap (contributions width row nextRow ind norm)) q) := by
  unfold transferList
  rw [fold_lookup]
  simp [merge]

theorem scoresAt_perm (xs ys : List Entry) (p : xs.Perm ys) (q : Key) :
    mergeAll (scoresAt xs q)=mergeAll (scoresAt ys q) := by
  apply mergeAll_perm
  unfold scoresAt
  exact (p.filter _).map _

theorem transfer_perm (width row nextRow : Nat) (ind : Bool) (norm : Int) (a b : Table)
    (h:a.toList.Perm b.toList) (q : Key) :
    (transferList width row nextRow ind norm a)[q]? =
    (transferList width row nextRow ind norm b)[q]? := by
  rw [transfer_lookup,transfer_lookup]
  exact scoresAt_perm _ _ (h.flatMap (fun _ _=>List.Perm.refl _)) q

theorem table_nodup (t : Table) : t.toList.Nodup := by
  have h:=Std.HashMap.distinct_keys_toList (m:=t)
  apply h.imp
  intro a b hn eq
  subst b
  simp at hn

/-- The existing certificate comparison really tests equality of every
    key/value lookup, not just equality of final costs or hash layout. -/
theorem same_lookup (a b : Table) (h:same a b=true) : ∀ q : Key,a[q]?=b[q]? := by
  unfold same at h
  have hb:(a.size==b.size)=true := by
    cases e:(a.size==b.size) <;> simp [e] at h ⊢
  have hs : a.size=b.size := by simpa using hb
  have ha : a.toList.all (fun (k,v)=>b[k]? == some v)=true := by simpa only [hb,Bool.true_and] using h
  have all : ∀ p∈a.toList,b[p.1]?=some p.2 := by
    intro p hp
    have z:=(List.all_eq_true.mp ha) p hp
    simpa using z
  have sub : a.toList.toFinset⊆b.toList.toFinset := by
    intro p hp
    rcases p with ⟨k,v⟩
    have m:=List.mem_toFinset.mp hp
    exact List.mem_toFinset.mpr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (all _ m))
  have eq : a.toList.toFinset=b.toList.toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup (table_nodup b),
      List.toFinset_card_of_nodup (table_nodup a),Std.HashMap.length_toList,Std.HashMap.length_toList,hs]
  intro q
  cases ea:a[q]? with
  | some v =>
    exact (all _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ea)).symm
  | none =>
    cases eb:b[q]? with
    | none => rfl
    | some v =>
      have bm:=Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr eb
      have am:(q,v)∈a.toList := by
        apply List.mem_toFinset.mp
        rw [eq]
        exact List.mem_toFinset.mpr bm
      have z:=Std.HashMap.mem_toList_iff_getElem?_eq_some.mp am
      rw [ea] at z
      contradiction

#print axioms fold_lookup
#print axioms transfer_lookup
#print axioms transfer_perm
#print axioms same_lookup
end PerforatedGridProofStripTable

end
