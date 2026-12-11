module

public import StripEnum

@[expose] public section

namespace PerforatedGridProofStripPlain
open PerforatedGridProofStrip PerforatedGridProofStripDP PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum

def distinct (t : Plain) : Prop := (t.map Prod.fst).Nodup

theorem keys_add (t : Plain) (a : Entry) (q : Key) :
    q∈(add t a).map Prod.fst ↔ q=a.1 ∨ q∈t.map Prod.fst := by
  induction t with
  | nil => simp [add]
  | cons b bs ih =>
    unfold add
    by_cases h:a.1=b.1
    · rw [if_pos h]
      obtain ⟨v,hv⟩:=merge_some_nonempty (some b.2) a.2
      rw [hv]
      simp [h]
    · rw [if_neg h]
      simp only [List.map_cons,List.mem_cons,ih]
      tauto

theorem distinct_add (t : Plain) (a : Entry) (ht : distinct t) : distinct (add t a) := by
  induction t with
  | nil => simp [distinct,add]
  | cons b bs ih =>
    unfold distinct at ht ⊢
    simp only [List.map_cons,List.nodup_cons] at ht
    unfold add
    by_cases h:a.1=b.1
    · rw [if_pos h]
      obtain ⟨v,hv⟩:=merge_some_nonempty (some b.2) a.2
      rw [hv]
      exact List.nodup_cons.mpr ht
    · rw [if_neg h]
      simp only [List.map_cons,List.nodup_cons]
      exact ⟨fun m=>by
        rcases (keys_add bs a b.1).mp m with e|m
        · exact h e.symm
        · exact ht.1 m,ih ht.2⟩

theorem distinct_fold (xs t : Plain) (ht : distinct t) : distinct (xs.foldl add t) := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a xs ih => exact ih (add t a) (distinct_add t a ht)

theorem absent_get (t : Plain) (q : Key) (h:q∉t.map Prod.fst) : get t q=none := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [get_cons,if_neg (Ne.symm h.1)]
    exact ih h.2

theorem present_get (t : Plain) (a : Entry) (hd:distinct t) (hm:a∈t) : get t a.1=some a.2 := by
  induction t with
  | nil => simp at hm
  | cons b bs ih =>
    unfold distinct at hd
    simp only [List.map_cons,List.nodup_cons] at hd
    rcases List.mem_cons.mp hm with eq|hm
    · subst b
      rw [get_cons,if_pos rfl,absent_get bs a.1 hd.1,merge_none]
    · have neq:b.1≠a.1 := by
        intro h
        apply hd.1
        rw [h]
        exact List.mem_map.mpr ⟨a,hm,rfl⟩
      rw [get_cons,if_neg neq]
      exact ih hd.2 hm

theorem equal_get (a b : Plain) (h:equal a b=true) : ∀ q : Key,get a q=get b q := by
  unfold equal at h
  have ha : a.all (fun (k,_)=>get a k==get b k)=true := by
    cases e:a.all (fun (k,_)=>get a k==get b k) <;> simp [e] at h ⊢
  have hb : b.all (fun (k,_)=>get a k==get b k)=true := by simpa only [ha,Bool.true_and] using h
  intro q
  by_cases aq:q∈a.map Prod.fst
  · obtain ⟨v,hv,he⟩:=List.mem_map.mp aq
    subst q
    simpa using (List.all_eq_true.mp ha) v hv
  · by_cases bq:q∈b.map Prod.fst
    · obtain ⟨v,hv,he⟩:=List.mem_map.mp bq
      subst q
      simpa using (List.all_eq_true.mp hb) v hv
    · rw [absent_get a q aq,absent_get b q bq]

theorem distinct_nodup (t : Plain) (h:distinct t) : t.Nodup := by
  exact List.Nodup.of_map Prod.fst h

theorem mem_get_iff (t : Plain) (a : Entry) (h:distinct t) : a∈t ↔ get t a.1=some a.2 := by
  constructor
  · exact present_get t a h
  · intro hg
    by_cases hk:a.1∈t.map Prod.fst
    · obtain ⟨b,hb,he⟩:=List.mem_map.mp hk
      have hbv:=present_get t b h hb
      rw [he,hg] at hbv
      have e:b.2=a.2 := (Option.some.inj hbv).symm
      have eq:b=a := Prod.ext he e
      simpa [eq] using hb
    · rw [absent_get t a.1 hk] at hg
      contradiction

theorem distinct_get_perm (a b : Plain) (ha:distinct a) (hb:distinct b)
    (eq:∀ q : Key,get a q=get b q) : a.Perm b := by
  apply (List.perm_ext_iff_of_nodup (distinct_nodup a ha) (distinct_nodup b hb)).mpr
  intro x
  rw [mem_get_iff a x ha,mem_get_iff b x hb,eq]

theorem step_distinct (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) :
    distinct (step W row next ind norm t) := distinct_fold _ [] (by simp [distinct])

theorem step_congr (W row next : Nat) (ind : Bool) (norm : Int) (a b : Plain)
    (ha:distinct a) (hb:distinct b) (eq:∀ q : Key,get a q=get b q) :
    ∀ q : Key,get (step W row next ind norm a) q=get (step W row next ind norm b) q := by
  intro q
  unfold step
  rw [fold_add_get,fold_add_get]
  change merge none (mergeAll (scoresAt _ q)) = merge none (mergeAll (scoresAt _ q))
  rw [show merge none (mergeAll (scoresAt (a.flatMap (contributions W row next ind norm)) q)) =
    mergeAll (scoresAt (a.flatMap (contributions W row next ind norm)) q) from rfl]
  change _=mergeAll (scoresAt (b.flatMap (contributions W row next ind norm)) q)
  exact scoresAt_perm _ _ ((distinct_get_perm a b ha hb eq).flatMap (fun _ _=>List.Perm.refl _)) q

theorem cycle_distinct (w : Nat) (ind : Bool) (t : Plain) : distinct (PerforatedGridProofStripEnum.cycle w ind t) := by
  unfold PerforatedGridProofStripEnum.cycle
  exact step_distinct _ _ _ _ _ _

theorem run_distinct (w : Nat) (ind : Bool) (n : Nat) : distinct (run w ind n) := by
  cases n with
  | zero => simp [run,start,distinct]
  | succ n => exact cycle_distinct _ _ _

theorem cycle_congr (w : Nat) (ind : Bool) (a b : Plain)
    (ha:distinct a) (hb:distinct b) (eq:∀ q : Key,get a q=get b q) :
    ∀ q : Key,get (PerforatedGridProofStripEnum.cycle w ind a) q=get (PerforatedGridProofStripEnum.cycle w ind b) q := by
  unfold PerforatedGridProofStripEnum.cycle
  apply step_congr
  · exact step_distinct _ _ _ _ _ _
  · exact step_distinct _ _ _ _ _ _
  · apply step_congr
    · exact step_distinct _ _ _ _ _ _
    · exact step_distinct _ _ _ _ _ _
    · exact step_congr _ _ _ _ _ _ _ ha hb eq

theorem future (w : Nat) (ind : Bool) (b : Nat) (fix:equal (run w ind b) (run w ind (b+1))=true)
    (s : Score) (v:observe (run w ind b)=s) :
    ∀ n≥b, observe (run w ind n)=s := by
  have e:=equal_get _ _ fix
  have tail : ∀ j : Nat,∀ q : Key,get (run w ind (b+j)) q=get (run w ind b) q := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro q
      rw [Nat.add_succ,run]
      have z: get (PerforatedGridProofStripEnum.cycle w ind (run w ind b)) q=get (run w ind b) q := (e q).symm
      exact (cycle_congr w ind _ _ (run_distinct _ _ _) (run_distinct _ _ _) ih q).trans z
  intro n hn
  have eq: b+(n-b)=n := by omega
  have p:=distinct_get_perm (run w ind (b+(n-b))) (run w ind b) (run_distinct _ _ _) (run_distinct _ _ _) (tail (n-b))
  rw [eq] at p
  exact (mergeAll_perm _ _ (p.map _)).trans v

#print axioms distinct_get_perm
#print axioms future
end PerforatedGridProofStripPlain

end
