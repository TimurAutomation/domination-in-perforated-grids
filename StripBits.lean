module

public import StripTrace
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section

namespace PerforatedGridProofStripBits
open PerforatedGridProofStripRows PerforatedGridProofStripTrace

def bitAt (m : Nat) (x : Int) : Bool :=
  if x<0 then false else m.testBit x.toNat

def bits (W m : Nat) : Finset Int :=
  ((Finset.range W).filter (fun x=>m.testBit x)).image Int.ofNat

theorem bits_mem (W m : Nat) (x : Int) :
    x∈bits W m ↔ 0≤x ∧ x<(W:Int) ∧ bitAt m x=true := by
  unfold bits
  constructor
  · intro h
    obtain ⟨k,hk,he⟩:=Finset.mem_image.mp h
    obtain ⟨hW,hb⟩:=Finset.mem_filter.mp hk
    have hk':=Finset.mem_range.mp hW
    subst x
    change 0≤(k:Int) ∧ (k:Int)<(W:Int) ∧ bitAt m (k:Int)=true
    exact ⟨by omega,by omega,by simpa [bitAt] using hb⟩
  · rintro ⟨hx,hW,hb⟩
    have k : (x.toNat:Int)=x := by omega
    refine Finset.mem_image.mpr ⟨x.toNat,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,k⟩
    simpa [bitAt,show ¬x<0 by omega] using hb

theorem bounded_bit_mem (W m : Nat) (hm : m<2^W) (x : Int) :
    x∈bits W m ↔ bitAt m x=true := by
  rw [bits_mem]
  constructor
  · exact fun h=>h.2.2
  · intro h
    have hx:0≤x := by
      by_contra no
      simp [bitAt,show x<0 by omega] at h
    have hb : m.testBit x.toNat=true := by simpa [bitAt,show ¬x<0 by omega] using h
    have hw:x.toNat<W := by
      by_contra no
      have pow : 2^W≤2^x.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have e:=Nat.ge_two_pow_of_testBit hb
      omega
    exact ⟨hx,by omega,h⟩

theorem bits_injective_bounded (W a b : Nat) (ha : a<2^W) (hb : b<2^W)
    (eq : bits W a=bits W b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro k
  have e : (k:Int)∈bits W a ↔ (k:Int)∈bits W b := by rw [eq]
  rw [bounded_bit_mem W a ha,bounded_bit_mem W b hb] at e
  simp [bitAt] at e
  exact e

theorem land_subset (W a b : Nat) (ha : a<2^W) (hb : b<2^W) :
    a &&& b=a ↔ bits W a⊆bits W b := by
  constructor
  · intro h x hx
    rw [bounded_bit_mem W a ha] at hx
    rw [bounded_bit_mem W b hb]
    have nonneg:0≤x := by by_contra n; simp [bitAt,show x<0 by omega] at hx
    have hbit:=congrArg (fun n:Nat=>n.testBit x.toNat) h
    simp [bitAt,show ¬x<0 by omega] at hx ⊢
    simp [Nat.testBit_and,hx] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases e : a.testBit k with
    | false => rfl
    | true =>
      have m:(k:Int)∈bits W a := (bounded_bit_mem W a ha _).mpr (by simpa [bitAt] using e)
      have z:=(bounded_bit_mem W b hb _).mp (h m)
      simpa [bitAt] using z

theorem land_disjoint (W a b : Nat) (ha : a<2^W) (hb : b<2^W) :
    a &&& b=0 ↔ ∀ x∈bits W a,x∉bits W b := by
  constructor
  · intro h x hx hy
    rw [bounded_bit_mem W a ha] at hx
    rw [bounded_bit_mem W b hb] at hy
    have nonneg:0≤x := by by_contra n; simp [bitAt,show x<0 by omega] at hx
    simp [bitAt,show ¬x<0 by omega] at hx hy
    have hbit:=congrArg (fun n:Nat=>n.testBit x.toNat) h
    simp [Nat.testBit_and,hx,hy] at hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.zero_testBit]
    cases e:a.testBit k
    · rfl
    · have ma:(k:Int)∈bits W a := (bounded_bit_mem W a ha _).mpr (by simpa [bitAt] using e)
      have nb:=h _ ma
      rw [bounded_bit_mem W b hb] at nb
      simp [bitAt] at nb
      simp [nb]

theorem horizontal_bits (W m : Nat) (hm : m<2^W) :
    m &&& (m<<<1)=0 ↔ ∀ x∈bits W m,x+1∉bits W m := by
  constructor
  · intro h x hx hy
    rw [bounded_bit_mem W m hm] at hx hy
    have nonneg:0≤x := by by_contra n; simp [bitAt,show x<0 by omega] at hx
    have e:(x+1).toNat=x.toNat+1 := by omega
    simp [bitAt,show ¬x<0 by omega,show ¬x+1<0 by omega,e] at hx hy
    have hbit:=congrArg (fun n:Nat=>n.testBit (x.toNat+1)) h
    simp [Nat.testBit_and,Nat.testBit_shiftLeft,hx,hy] at hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit]
    cases k with
    | zero => simp
    | succ k =>
      cases e:m.testBit k
      · simp [e]
      · have ma:(k:Int)∈bits W m := (bounded_bit_mem W m hm _).mpr (by simpa [bitAt] using e)
        have nb:=h _ ma
        rw [bounded_bit_mem W m hm] at nb
        have eq:((k:Int)+1).toNat=k+1 := by omega
        simp [bitAt,show ¬(k:Int)+1<0 by omega,eq] at nb
        simp [e,nb,Nat.succ_eq_add_one]

def unmetMask (row prev cur : Nat) : Nat :=
  row ^^^ (row &&& (cur ||| (cur<<<1) ||| (cur>>>1) ||| prev))

theorem unmet_bound (W row prev cur : Nat) (hr : row<2^W) :
    unmetMask row prev cur<2^W := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have h:row.testBit i=false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hi))
  simp [unmetMask,h]

theorem unmet_bit (row prev cur : Nat) (i : Nat) :
    (unmetMask row prev cur).testBit i =
      (row.testBit i && !(cur.testBit i || (decide (1≤i) && cur.testBit (i-1)) ||
         cur.testBit (i+1) || prev.testBit i)) := by
  simp only [unmetMask,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Nat.add_comm 1 i]
  cases row.testBit i <;> simp

theorem unmet_exact (W row prev cur : Nat) (hr : row<2^W) (hp : prev<2^W) (hc : cur<2^W) :
    bits W (unmetMask row prev cur)=pendingRow (bits W row) (bits W prev) (bits W cur) := by
  ext x
  rw [pendingRow_mem,bounded_bit_mem W _ (unmet_bound W row prev cur hr),
    bounded_bit_mem W row hr,bounded_bit_mem W prev hp,
    bounded_bit_mem W cur hc,bounded_bit_mem W cur hc,bounded_bit_mem W cur hc]
  by_cases neg:x<0
  · simp [bitAt,neg]
  · have xp:(x+1).toNat=x.toNat+1 := by omega
    by_cases zero:x=0
    · subst x
      change (unmetMask row prev cur).testBit 0=true ↔
        row.testBit 0=true ∧ ¬cur.testBit 0=true ∧ ¬false=true ∧
          ¬cur.testBit 1=true ∧ ¬prev.testBit 0=true
      rw [unmet_bit]
      simp only [show ¬1≤(0:Nat) by decide,decide_false,Bool.false_and,Bool.or_false]
      cases row.testBit 0 <;> cases cur.testBit 0 <;>
        cases cur.testBit 1 <;> cases prev.testBit 0 <;> decide
    · have xm:(x-1).toNat=x.toNat-1 := by omega
      have k:1≤x.toNat := by omega
      simp only [bitAt,if_neg neg,if_neg (show ¬x-1<0 by omega),
        if_neg (show ¬x+1<0 by omega),xp,xm,unmet_bit,k,decide_true, Bool.true_and]
      cases row.testBit x.toNat <;> cases cur.testBit x.toNat <;>
        cases cur.testBit (x.toNat-1) <;> cases cur.testBit (x.toNat+1) <;>
        cases prev.testBit x.toNat <;> decide

/-- All Boolean restrictions in the existing transition are exactly the
    finite-set restrictions of the verified graph trace. -/
theorem transition_bits (W row next prev need cur : Nat) (ind : Bool)
    (hr : row<2^W) (hn : next<2^W) (hp : prev<2^W) (hd : need<2^W) (hc : cur<2^W) :
    (cur &&& row=cur ∧ need &&& cur=need ∧
      (ind=true → cur &&& (cur<<<1)=0 ∧ prev &&& cur=0) ∧
      unmetMask row prev cur &&& next=unmetMask row prev cur) ↔
    legal (bits W row) (bits W next) ind (bits W prev,bits W need)
      (bits W cur,bits W (unmetMask row prev cur)) := by
  rw [land_subset W cur row hc hr,land_subset W need cur hd hc,
    land_subset W (unmetMask row prev cur) next (unmet_bound W row prev cur hr) hn,
    horizontal_bits W cur hc,land_disjoint W prev cur hp hc]
  unfold legal
  simp only [unmet_exact W row prev cur hr hp hc,true_and]

#print axioms bits_injective_bounded
#print axioms horizontal_bits
#print axioms unmet_exact
#print axioms transition_bits
end PerforatedGridProofStripBits

end
