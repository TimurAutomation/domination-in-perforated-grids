module

public import StripBits
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace PerforatedGridProofStripBits
open PerforatedGridProofStripRows

/-- Every finite row of width W has a bounded integer mask, not just the
    masks reached by the executable enumeration. -/
theorem bits_surjective_bounded (W : Nat) (R : Finset Int)
    (bound : ∀ x∈R,0≤x ∧ x<(W:Int)) :
    ∃ m<2^W,bits W m=R := by
  induction W generalizing R with
  | zero =>
    have e:R=∅ := by
      ext x
      simp only [Finset.notMem_empty,iff_false]
      intro h
      have hb:=bound x h
      omega
    subst R
    exact ⟨0,by decide,by ext x; simp [bits_mem,bitAt]⟩
  | succ W ih =>
    let Q := R.erase (W:Int)
    have bq : ∀ x∈Q,0≤x ∧ x<(W:Int) := by
      intro x hx
      obtain ⟨ne,hm⟩:=Finset.mem_erase.mp hx
      have hb:=bound x hm
      omega
    obtain ⟨m,hm,he⟩:=ih Q bq
    by_cases top:(W:Int)∈R
    · refine ⟨2^W+m,by rw [Nat.pow_succ]; omega,?_⟩
      ext x
      rw [bits_mem]
      by_cases hx:0≤x
      · by_cases hw:x<(W:Int)
        · have k:x.toNat<W := by omega
          have ne:x≠(W:Int) := by omega
          have em:x∈Q ↔ x∈R := by simp [Q,ne]
          rw [←em,←he,bits_mem]
          simp [bitAt,show ¬x<0 by omega,hx,hw,show x<(W:Int)+1 by omega,
            Nat.testBit_two_pow_add_gt k]
        · by_cases e:x=(W:Int)
          · subst x
            have hbit: (2^W+m).testBit W=true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
              (by omega) (by rw [Nat.pow_succ]; omega)
            simp [bitAt,top,hbit]
          · have no:x∉R := fun z=>by have hh:=bound x z; omega
            have out:¬x<(W:Int)+1 := by omega
            simp [no,out]
      · have no:x∉R := fun z=>by have hh:=bound x z; omega
        simp [no,show ¬0≤x by omega]
    · refine ⟨m,lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
      have eq:bits (W+1) m=bits W m := by
        ext x
        rw [bounded_bit_mem W m hm,bounded_bit_mem (W+1) m (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))]
      rw [eq,he]
      exact Finset.erase_eq_of_notMem top

theorem count_fold (xs : List Nat) (m n : Nat) :
    xs.foldl (fun n x=>n+(if m.testBit x then 1 else 0)) n =
      n+(xs.filter (fun x=>m.testBit x)).length := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.filter_cons]
    cases h:m.testBit x <;> simp [h] <;> omega

theorem countBits_card (W m : Nat) : countBits W m=(bits W m).card := by
  unfold countBits bits
  rw [count_fold,Nat.zero_add,Finset.card_image_of_injective]
  · have h : ((List.range W).filter (fun x=>m.testBit x)).toFinset =
        (Finset.range W).filter (fun x=>m.testBit x) := by
      ext x
      simp
    rw [←h,List.toFinset_card_of_nodup]
    exact List.Nodup.filter _ List.nodup_range
  · intro a b e
    change (a:Int)=(b:Int) at e
    omega

theorem fullMask_bit (w i : Nat) : (fullMask w).testBit i=decide (i<3*w) := by
  exact Nat.testBit_two_pow_sub_one _ _

theorem mask_fold_bit (xs : List Nat) (a i : Nat) :
    (xs.foldl (fun a x=>if x%3==1 then a else a ||| (1<<<x)) a).testBit i=true ↔
      a.testBit i=true ∨ (i∈xs ∧ i%3≠1) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.mem_cons]
    by_cases hx:x%3=1
    · by_cases e:i=x
      · subst i; simp [hx]
      · simp [hx,e]
    · have b : (1<<<x).testBit i=decide (x=i) := by
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
      by_cases e:i=x
      · subst i; simp [hx,b]
      · simp [hx,b,e,Ne.symm e]

theorem midMask_bit (w i : Nat) :
    (midMask w).testBit i=true ↔ i<3*w ∧ i%3≠1 := by
  unfold midMask
  rw [mask_fold_bit]
  simp

theorem midMask_bound (w : Nat) : midMask w<2^(3*w) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases h:(midMask w).testBit i
  · rfl
  · have e:=(midMask_bit w i).mp h
    omega

#print axioms bits_surjective_bounded
#print axioms countBits_card
#print axioms fullMask_bit
#print axioms midMask_bit
#print axioms midMask_bound
end PerforatedGridProofStripBits

end
