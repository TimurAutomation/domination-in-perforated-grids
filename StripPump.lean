module

public import StripResults
public import Init.Data.List.OfFn

@[expose] public section

namespace PerforatedGridProofStripPump
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStripRows PerforatedGridProofStripHistory PerforatedGridProofStripIndex PerforatedGridProofStripGraph PerforatedGridProofStripInverse PerforatedGridProofStripFinal PerforatedGridProofStripEnum PerforatedGridProofStripTable

def lastKey (p : Key) (es : List Edge) : Key :=
  es.foldl (fun _ e=>e.1) p

theorem finish_key (a : Entry) (es : List Edge) :
    (finish a es).1=lastKey a.1 es := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact ih _

theorem lastKey_append (p : Key) (es fs : List Edge) :
    lastKey p (es++fs)=lastKey (lastKey p es) fs := by
  simp [lastKey,List.foldl_append]

theorem valid_append (ps qs : List Phase) (p : Key) (es fs : List Edge)
    (a:valid ps p es) (b:valid qs (lastKey p es) fs) :
    valid (ps++qs) p (es++fs) := by
  induction ps generalizing p es with
  | nil =>
    have e:es=[] := a
    subst es
    exact b
  | cons ph ps ih =>
    cases es with
    | nil => exact False.elim a
    | cons e es => exact ⟨a.1,ih e.1 es a.2 b⟩

theorem schedule_append (a b : Nat) :
    schedule 4 false (a+b)=schedule 4 false a ++ schedule 4 false b := by
  induction b with
  | zero => simp [schedule]
  | succ b ih => rw [Nat.add_succ,schedule,ih,schedule,List.append_assoc]

def seg (n : Nat) (p q : Key) (c : Int) (es : List Edge) : Prop :=
  valid (schedule 4 false n) p es ∧ lastKey p es=q ∧ (es.map Prod.snd).sum=c

theorem seg_append {a b : Nat} {p q r : Key} {c d : Int} {es fs : List Edge}
    (ha:seg a p q c es) (hb:seg b q r d fs) : seg (a+b) p r (c+d) (es++fs) := by
  obtain ⟨av,ak,ac⟩:=ha
  obtain ⟨bv,bk,bc⟩:=hb
  refine ⟨?_,?_,?_⟩
  · rw [schedule_append]
    apply valid_append _ _ _ _ _ av
    rw [ak]
    exact bv
  · rw [lastKey_append,ak,bk]
  · simp [ac,bc]

def P : List Edge := [((585,2048),4),((2048,292),1),((292,1025),-5),((1097,0),4),((256,2084),1),((2084,641),-5),((649,0),4),((0,2404),0),((2404,1),-3),((777,0),4),((32,2052),1),((2180,529),-5),((529,64),3),((64,2316),1),((2316,33),-4),((801,0),4),((0,2124),0),((2124,769),-4)]
def A : List Edge := [((801,0),4),((0,2124),0),((2124,769),-4)]
def B : List Edge := [((777,32),4),((32,2052),1),((2180,529),-5),((529,64),3),((64,2316),1),((2316,33),-4),((801,0),4),((0,2124),0),((2124,769),-4)]
def Q : List Edge := [((777,32),4),((32,2052),1),((2180,529),-5),((529,64),3),((68,2304),2),((2321,0),-4)]
def s : Key := (2124,769)

set_option maxRecDepth 32768 in
theorem prefix_ok : seg 6 (0,0) s 1 P := by
  simp only [seg,P,s,schedule,phases,List.nil_append,List.cons_append,PerforatedGridProofStripHistory.valid,outgoing,edges_exact,lastKey,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
theorem A_ok : seg 1 s s 0 A := by
  simp only [seg,A,s,schedule,phases,List.nil_append,List.cons_append,PerforatedGridProofStripHistory.valid,outgoing,edges_exact,lastKey,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
theorem B_ok : seg 3 s s 0 B := by
  simp only [seg,B,s,schedule,phases,List.nil_append,List.cons_append,PerforatedGridProofStripHistory.valid,outgoing,edges_exact,lastKey,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
theorem suffix_ok : seg 2 s (2321,0) 1 Q := by
  simp only [seg,Q,s,schedule,phases,List.nil_append,List.cons_append,PerforatedGridProofStripHistory.valid,outgoing,edges_exact,lastKey,List.foldl_cons,List.foldl_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  repeat' apply And.intro
  all_goals decide +kernel

def codeWord (b : Bool) : List Edge := if b then B else A++A++A

theorem word_ok (b : Bool) : seg 3 s s 0 (codeWord b) := by
  cases b
  · exact seg_append (seg_append A_ok A_ok) A_ok
  · exact B_ok

def words : List Bool→List Edge
  | [] => []
  | b::bs => codeWord b ++ words bs

theorem words_ok (bs : List Bool) : seg (3*bs.length) s s 0 (words bs) := by
  induction bs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    have z:=seg_append (word_ok b) ih
    simpa [words,Nat.mul_add,Nat.add_comm] using z

def rep : Nat→List Edge
  | 0 => []
  | n+1 => rep n++A

theorem rep_ok (n : Nat) : seg n s s 0 (rep n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => simpa [rep] using seg_append ih A_ok

def history (bs : List Bool) (r : Nat) : List Edge :=
  P ++ words bs ++ rep r ++ Q

theorem history_ok (bs : List Bool) (r : Nat) :
    seg (8+3*bs.length+r) (0,0) (2321,0) 2 (history bs r) := by
  have z:=seg_append (seg_append (seg_append prefix_ok (words_ok bs)) (rep_ok r)) suffix_ok
  have e:6+3*bs.length+r+2=8+3*bs.length+r := by omega
  rw [e] at z
  exact z

theorem history_accepted (bs : List Bool) (r : Nat) :
    history bs r∈acceptedHistory 4 false (8+3*bs.length+r) := by
  obtain ⟨hv,hk,hc⟩:=history_ok bs r
  unfold acceptedHistory
  rw [List.mem_filter,walk_mem]
  refine ⟨hv,?_⟩
  rw [finish_key]
  change ((lastKey (0,0) (history bs r)).2 == 0) = true
  rw [hk]
  rfl

theorem history_weight (bs : List Bool) (r : Nat) :
    (pathCover 4 (8+3*bs.length+r) (history bs r)).card=8*(8+3*bs.length+r)+2 := by
  have h:=path_weight 4 (8+3*bs.length+r) false (history bs r) (by omega) (history_accepted bs r)
  have z: (List.map Prod.snd (history bs r)).sum=2 := (history_ok bs r).2.2
  rw [z] at h
  omega

theorem codeWord_ne : codeWord true≠codeWord false := by decide +kernel
theorem words_length (bs : List Bool) : (words bs).length=9*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [words,codeWord,A,B,ih] <;> omega

theorem words_inj : Function.Injective words := by
  intro a
  induction a with
  | nil =>
    intro b eq
    have z:=congrArg List.length eq
    rw [words_length,words_length] at z
    have e : 9*0=9*b.length := z
    exact (List.length_eq_zero_iff.mp (by omega : b.length=0)).symm
  | cons a as ih =>
    intro b eq
    cases b with
    | nil =>
      have z:=congrArg List.length eq
      rw [words_length,words_length] at z
      simp at z
    | cons b bs =>
      have e:a=b := by
        have z:=congrArg List.head? eq
        cases a <;> cases b <;> simp [words,codeWord,A,B] at z ⊢
      subst b
      have t:words as=words bs := List.append_cancel_left eq
      rw [ih t]

theorem history_inj (r : Nat) : Function.Injective (fun bs=>history bs r) := by
  intro a b e
  apply words_inj
  unfold history at e
  exact List.append_cancel_left (List.append_cancel_right (List.append_cancel_right e))

def binaryWords : Nat → Finset (List Bool)
  | 0 => {[]}
  | k+1 => (binaryWords k).image (List.cons false) ∪ (binaryWords k).image (List.cons true)

theorem binary_length (k : Nat) (bs : List Bool) (h:bs∈binaryWords k) : bs.length=k := by
  induction k generalizing bs with
  | zero => simpa [binaryWords] using h
  | succ k ih =>
    rw [binaryWords] at h
    rcases Finset.mem_union.mp h with h|h <;>
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h <;> simp [ih a ha]

theorem binary_card (k : Nat) : (binaryWords k).card=2^k := by
  induction k with
  | zero => simp [binaryWords]
  | succ k ih =>
    have dis : Disjoint ((binaryWords k).image (List.cons false))
        ((binaryWords k).image (List.cons true)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨y,hy,e⟩:=Finset.mem_image.mp hb
      cases e
    rw [binaryWords,Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (fun _ _ h=>(List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h=>(List.cons.inj h).2),ih,pow_succ]
    omega

theorem growth (h : Nat) (hh:8≤h) :
    2^((h-8)/3) ≤ ((coverSets 4 h false).filter (fun D=>D.card=8*h+2)).card := by
  classical
  let k:Nat := (h-8)/3
  let r:Nat := (h-8)%3
  have decomp:8+3*k+r=h := by dsimp [k,r]; omega
  let f : List Bool→Finset Cell := fun bs=>pathCover 4 h (history bs r)
  have len (bs:List Bool) (hb:bs∈binaryWords k) : 8+3*bs.length+r=h := by rw [binary_length k bs hb]; exact decomp
  have acc (bs:List Bool) (hb:bs∈binaryWords k) : history bs r∈acceptedHistory 4 false h := by
    simpa only [len bs hb] using history_accepted bs r
  have inj : Set.InjOn f ↑(binaryWords k) := by
    intro a ha b hb e
    exact history_inj r (pathCover_inj 4 h false _ _ (acc a ha) (acc b hb) (by omega) e)
  let T : Finset (Finset Cell) := (binaryWords k).image f
  have sub:T⊆(coverSets 4 h false).filter (fun D=>D.card=8*h+2) := by
    intro D hd
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hd
    apply Finset.mem_filter.mpr
    refine ⟨(mem_coverSets _ _ _ _).mpr (path_cover_valid _ _ _ _ (by omega) (acc b hb)),?_⟩
    unfold f
    simpa only [len b hb] using history_weight b r
  have cnt:T.card=2^k := by
    rw [show T=(binaryWords k).image f from rfl,Finset.card_image_of_injOn inj,binary_card]
  exact cnt ▸ Finset.card_le_card sub

#print axioms history_accepted
#print axioms history_weight
#print axioms growth
end PerforatedGridProofStripPump

end
