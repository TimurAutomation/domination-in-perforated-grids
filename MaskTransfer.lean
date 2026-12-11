module

public import StripFinal
public import StripIndexed
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace PerforatedGridProofMaskTransfer
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripDP PerforatedGridProofStripBridge PerforatedGridProofStripTrace PerforatedGridProofStripBits PerforatedGridProofStripHistory PerforatedGridProofStripIndex PerforatedGridProofStripEdgeProof PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripAggregate PerforatedGridProofStripGraph PerforatedGridProofStripInverse PerforatedGridProofStripFinal PerforatedGridProofStripIndexed PerforatedGridProofStripTrie

/-- Arbitrary occupancy, not a periodic rectangle: every fine row is supplied
    by a bounded mask, and the row beyond the boundary is exactly empty. -/
structure Board where
  w : Nat
  h : Nat
  masks : Nat → Nat
  bounded : ∀ i, masks i < 2^(3*w)
  positive : 0<h

def Board.mask (B : Board) (i : Nat) : Nat :=
  if i<3*B.h then B.masks i else 0

theorem Board.mask_bound (B : Board) (i : Nat) : B.mask i<2^(3*B.w) := by
  unfold Board.mask
  split
  · exact B.bounded i
  · exact Nat.two_pow_pos _

def Board.vertexSet (B : Board) : Finset Cell :=
  assemble (3*B.h) (fun i=>bits (3*B.w) (B.mask i))

theorem Board.vertex_row (B : Board) (i : Nat) (hi:i<3*B.h) :
    rowOf B.vertexSet (i:Int)=bits (3*B.w) (B.mask i) :=
  row_assemble _ _ _ hi

theorem Board.vertex_bounds (B : Board) (p : Cell) (hp:p∈B.vertexSet) :
    0≤p.1 ∧ p.1<3*(B.w:Int) ∧ 0≤p.2 ∧ p.2<3*(B.h:Int) := by
  rcases p with ⟨x,y⟩
  unfold Board.vertexSet at hp
  obtain ⟨i,hi,rfl,hx⟩:=(assemble_mem _ _ _ _).mp hp
  have b:=(bits_mem _ _ _).mp hx
  exact ⟨b.1,by omega,by omega,by omega⟩

theorem Board.vertex_row_out (B : Board) (y : Int) (out:y<0 ∨ 3*(B.h:Int)≤y) :
    rowOf B.vertexSet y=∅ := by
  ext x
  simp only [rowOf_mem,Finset.notMem_empty,iff_false]
  intro m
  have b:=B.vertex_bounds (x,y) m
  omega

def Board.phase (B : Board) (ind : Bool) (i : Nat) : Phase :=
  ⟨3*B.w,B.mask i,B.mask (i+1),ind,0⟩

def Board.phases (B : Board) (ind : Bool) : List Phase :=
  List.ofFn (fun i:Fin (3*B.h)=>B.phase ind i.val)

theorem Board.phases_length (B : Board) (ind : Bool) :
    (B.phases ind).length=3*B.h := by simp [Board.phases]

theorem Board.phases_at (B : Board) (ind : Bool) (i : Nat) (hi:i<(B.phases ind).length) :
    (B.phases ind)[i]=B.phase ind i := by
  simp [Board.phases]

def Board.accepted (B : Board) (ind : Bool) : List (List Edge) :=
  (walk (B.phases ind) (0,0)).filter (fun es=>(finish initialEntry es).1.2==0)

theorem Board.accepted_iff (B : Board) (ind : Bool) (es : List Edge) :
    es∈B.accepted ind ↔ es.length=3*B.h ∧
    (∀ i<3*B.h, atEdge es i∈outgoing (B.phase ind i) (before (0,0) es i)) ∧
    (atEdge es (3*B.h-1)).1.2=0 := by
  unfold Board.accepted
  rw [List.mem_filter,walk_mem,valid_index]
  constructor
  · rintro ⟨⟨len,steps⟩,last⟩
    have len':es.length=3*B.h := len.trans (B.phases_length ind)
    have hh:=B.positive
    have ne:es≠[] := by intro e; simp [e] at len'; omega
    have eq:(finish initialEntry es).1=(atEdge es (3*B.h-1)).1 := by
      rw [finish_last,if_neg ne,len']
    refine ⟨len',?_,?_⟩
    · intro i hi
      have z:=steps i (by simpa only [B.phases_length ind] using hi)
      rwa [B.phases_at] at z
    · have z: (finish initialEntry es).1.2=0 := by simpa using last
      simpa only [eq] using z
  · rintro ⟨len,steps,last⟩
    have hh:=B.positive
    have ne:es≠[] := by intro e; simp [e] at len; omega
    have eq:(finish initialEntry es).1=(atEdge es (3*B.h-1)).1 := by
      rw [finish_last,if_neg ne,len]
    refine ⟨⟨by simpa only [B.phases_length ind] using len,?_⟩,?_⟩
    · intro i hi
      rw [B.phases_at]
      exact steps i (by simpa only [B.phases_length ind] using hi)
    · simp [eq,last]

theorem Board.key_bounds (B : Board) (ind : Bool) (es : List Edge)
    (steps : ∀ i<3*B.h,atEdge es i∈outgoing (B.phase ind i) (before (0,0) es i)) :
    ∀ i<3*B.h,(atEdge es i).1.1<2^(3*B.w) ∧ (atEdge es i).1.2<2^(3*B.w) := by
  intro i hi
  induction i with
  | zero =>
    have e:=steps 0 hi
    have z: (0:Nat)<2^(3*B.w) := Nat.two_pow_pos _
    have k:=(edge_legal (3*B.w) (B.mask 0) (B.mask 1) ind 0 (0,0)
      (atEdge es 0).1 (atEdge es 0).2 (B.mask_bound _) (B.mask_bound _) z z).mp e
    exact ⟨k.1,k.2.1⟩
  | succ i ih =>
    have e:=steps (i+1) hi
    have z:=ih (by omega)
    have e':(atEdge es (i+1))∈edges (3*B.w) (B.mask (i+1)) (B.mask (i+1+1)) ind 0 (atEdge es i).1 := by
      simpa [outgoing,Board.phase,before] using e
    have k:=(edge_legal _ _ _ ind _ _ _ _ (B.mask_bound _) (B.mask_bound _) z.1 z.2).mp e'
    exact ⟨k.1,k.2.1⟩

theorem Board.before_bounds (B : Board) (ind : Bool) (es : List Edge)
    (steps : ∀ i<3*B.h,atEdge es i∈outgoing (B.phase ind i) (before (0,0) es i))
    (i : Nat) (hi:i<3*B.h) :
    (before (0,0) es i).1<2^(3*B.w) ∧ (before (0,0) es i).2<2^(3*B.w) := by
  cases i with
  | zero => exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  | succ i =>
    simpa [before] using B.key_bounds ind es steps i (by omega)

theorem Board.path_legal (B : Board) (ind : Bool) (es : List Edge) (acc:es∈B.accepted ind) :
    ∀ y : Int, legal (rowOf B.vertexSet y) (rowOf B.vertexSet (y+1)) ind
      (pathState B.w B.h es (y-1)) (pathState B.w B.h es y) := by
  obtain ⟨len,steps,last⟩:=(B.accepted_iff ind es).mp acc
  intro y
  by_cases inside:0≤y ∧ y<3*(B.h:Int)
  · let i:=y.toNat
    have ie:(i:Int)=y := by dsimp [i]; omega
    have hi:i<3*B.h := by dsimp [i]; omega
    have p:=B.before_bounds ind es steps i hi
    have e: (atEdge es i)∈edges (3*B.w) (B.mask i) (B.mask (i+1)) ind
      0 (before (0,0) es i) := steps i hi
    have L:=((edge_legal _ _ _ ind _ _ _ _ (B.mask_bound _) (B.mask_bound _) p.1 p.2).mp e).2.2.1
    rw [←ie,B.vertex_row i hi,before_bits B.w B.h es i hi,pathState_inside B.w B.h es i hi]
    by_cases next:i+1<3*B.h
    · have eq: (i:Int)+1=((i+1:Nat):Int) := by omega
      rw [eq,B.vertex_row (i+1) next]
      exact L
    · have eq:i=3*B.h-1 := by omega
      have yy:(i:Int)+1=3*(B.h:Int) := by omega
      rw [yy,B.vertex_row_out _ (Or.inr (by omega))]
      have zero:(atEdge es i).1.2=0 := by rw [eq,last]
      exact ⟨L.1,L.2.1,L.2.2.1,L.2.2.2.1,by simp [zero,bits_zero]⟩
  · have curr:=pathState_out B.w B.h es y (by omega)
    have row:=B.vertex_row_out y (by omega)
    have prev:(pathState B.w B.h es (y-1)).2=∅ := by
      by_cases e:y=3*(B.h:Int)
      · rw [e]
        exact last_state_pending B.w B.h es B.positive last
      · rw [pathState_out B.w B.h es (y-1) (by omega)]
    rw [curr,row]
    unfold legal
    simp [prev,pendingRow]

def Board.cover (B : Board) (ind : Bool) (D : Finset Cell) : Prop :=
  D⊆B.vertexSet ∧ (∀ p∈B.vertexSet,∃ q∈D,p=q ∨ adjacent p q) ∧
  (ind=true → independent D)

theorem Board.path_cover_valid (B : Board) (ind : Bool) (es : List Edge) (acc:es∈B.accepted ind) :
    B.cover ind (pathCover B.w B.h es) := by
  have L:=B.path_legal ind es acc
  have e:=trace_unique (3*B.h) B.vertexSet (pathRows B.w es) ind
    (pathState B.w B.h es) (pathState_chosen B.w B.h es) L
  rw [e] at L
  exact (graph_trace_exact _ _ _ _).mp L

/-- The compressed recurrence works for any phase schedule. -/
def applyPhases : List Phase → Plain → Plain
  | [], t => t
  | ph::ps, t => applyPhases ps (step ph.width ph.row ph.next ph.ind ph.norm t)

theorem applyPhases_get (ps : List Phase) (a b : Plain)
    (eq:∀ q:Key,get a q=get b q) :
    ∀ q:Key,get (applyPhases ps a) q=get (rawApply ps b) q := by
  induction ps generalizing a b with
  | nil => exact eq
  | cons ph ps ih =>
    rw [applyPhases,rawApply]
    apply ih
    intro q
    have x:=step_any ph.width ph.row ph.next ph.ind ph.norm a b eq q
    exact x.trans (compress_get (expand ph.width ph.row ph.next ph.ind ph.norm b) q)

def Board.eval (B : Board) (ind : Bool) : Score :=
  observe (applyPhases (B.phases ind) start)

theorem Board.eval_histories (B : Board) (ind : Bool) :
    B.eval ind=score ((B.accepted ind).map (fun es=>(es.map Prod.snd).sum)) := by
  unfold Board.eval
  rw [observe_get_eq _ _ (applyPhases_get (B.phases ind) start start (fun _=>rfl))]
  change observe (rawApply (B.phases ind) [initialEntry])=_
  rw [walk_apply]
  unfold Board.accepted observe
  rw [List.map_map]
  rw [show initialEntry.1=(0,0) from rfl]
  generalize walk (B.phases ind) (0,0)=l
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

#print axioms Board.path_cover_valid
#print axioms Board.eval_histories
theorem Board.cover_vertical (B : Board) (D : Finset Cell) (sub:D⊆B.vertexSet) :
    ∀ p∈D,0≤p.2 ∧ p.2<((3*B.h:Nat):Int) := by
  intro p hp
  have e:=B.vertex_bounds p (sub hp)
  exact ⟨e.2.2.1,by omega⟩

def Board.coverTrace (B : Board) (D : Finset Cell) (y : Int) : RowState :=
  trace (3*B.h) B.vertexSet (coverRows D) y

theorem Board.coverRows_assemble (B : Board) (D : Finset Cell) (sub:D⊆B.vertexSet) :
    assemble (3*B.h) (coverRows D)=D :=
  assemble_row _ _ (B.cover_vertical D sub)

theorem Board.coverTrace_legal (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D) :
    ∀ y : Int,legal (rowOf B.vertexSet y) (rowOf B.vertexSet (y+1)) ind
      (B.coverTrace D (y-1)) (B.coverTrace D y) := by
  apply (graph_trace_exact _ _ _ _).mpr
  rw [B.coverRows_assemble D hc.1]
  exact hc

theorem Board.coverTrace_out (B : Board) (D : Finset Cell) (y : Int)
    (out:y<0 ∨ 3*(B.h:Int)≤y) :
    B.coverTrace D y=(∅,∅) :=
  trace_outside _ _ _ (B.cover_vertical _ (Finset.Subset.refl _)) y (by omega)

theorem Board.coverTrace_last (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D) :
    (B.coverTrace D (3*(B.h:Int)-1)).2=∅ := by
  have adm:admissible (3*B.h) B.vertexSet (coverRows D) ind :=
    (trace_exact _ _ _ _).mpr (B.coverTrace_legal ind D hc)
  have e:((3*B.h:Nat):Int)-1=3*(B.h:Int)-1 := by omega
  rw [←e]
  exact last_pending_empty _ _ _ _ (B.cover_vertical _ (Finset.Subset.refl _)) adm

theorem Board.coverTrace_bounds (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D) (y : Int) :
    (∀ x∈(B.coverTrace D y).1,0≤x ∧ x<(3*B.w:Nat)) ∧
    (∀ x∈(B.coverTrace D y).2,0≤x ∧ x<(3*B.w:Nat)) := by
  have L:=B.coverTrace_legal ind D hc y
  constructor
  · intro x hx
    have v:=B.vertex_bounds (x,y) ((rowOf_mem _ _ _).mp (L.1 hx))
    exact ⟨v.1,by omega⟩
  · intro x hx
    have m:(x,y)∈B.vertexSet := (rowOf_mem _ _ _).mp
      ((pendingRow_mem _ _ _ _).mp hx).1
    have v:=B.vertex_bounds (x,y) m
    exact ⟨v.1,by omega⟩

noncomputable def Board.traceKey (B : Board) (D : Finset Cell) (y : Int) : Key :=
  (rowCode (3*B.w) (B.coverTrace D y).1,rowCode (3*B.w) (B.coverTrace D y).2)

theorem Board.traceKey_spec (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D) (y : Int) :
    (B.traceKey D y).1<2^(3*B.w) ∧ (B.traceKey D y).2<2^(3*B.w) ∧
    (bits (3*B.w) (B.traceKey D y).1,bits (3*B.w) (B.traceKey D y).2)=B.coverTrace D y := by
  obtain ⟨a,b⟩:=B.coverTrace_bounds ind D hc y
  have ha:=rowCode_spec (3*B.w) (B.coverTrace D y).1 a
  have hb:=rowCode_spec (3*B.w) (B.coverTrace D y).2 b
  exact ⟨ha.1,hb.1,Prod.ext ha.2 hb.2⟩

theorem Board.traceKey_out (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D)
    (y : Int) (out:y<0 ∨ 3*(B.h:Int)≤y) :
    B.traceKey D y=(0,0) := by
  have hkey:=B.traceKey_spec ind D hc y
  rw [B.coverTrace_out D y out] at hkey
  apply Prod.ext
  · apply bits_injective_bounded (3*B.w) _ _ hkey.1 (Nat.two_pow_pos _)
    rw [bits_zero]
    exact congrArg Prod.fst hkey.2.2
  · apply bits_injective_bounded (3*B.w) _ _ hkey.2.1 (Nat.two_pow_pos _)
    rw [bits_zero]
    exact congrArg Prod.snd hkey.2.2

noncomputable def Board.encodeEdges (B : Board) (D : Finset Cell) : List Edge :=
  List.ofFn (fun i:Fin (3*B.h)=>
    (B.traceKey D (i.val:Int),((B.coverTrace D (i.val:Int)).1.card:Int)))

theorem Board.encodeEdges_at (B : Board) (D : Finset Cell) (i : Nat) (hi:i<3*B.h) :
    atEdge (B.encodeEdges D) i =
      (B.traceKey D (i:Int),((B.coverTrace D (i:Int)).1.card:Int)) := by
  unfold atEdge Board.encodeEdges
  rw [List.getElem?_ofFn,dif_pos hi]
  rfl

theorem Board.encodeEdges_before (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D)
    (i : Nat) (hi:i<3*B.h) :
    before (0,0) (B.encodeEdges D) i=B.traceKey D ((i:Int)-1) := by
  cases i with
  | zero =>
    change (0,0)=B.traceKey D (-1)
    exact (B.traceKey_out ind D hc _ (Or.inl (by decide))).symm
  | succ i =>
    unfold before
    rw [if_neg (by omega : i+1≠0)]
    simp only [Nat.add_sub_cancel]
    rw [B.encodeEdges_at D i (by omega)]
    change B.traceKey D (i:Int)=B.traceKey D (((i+1:Nat):Int)-1)
    rw [show ((i+1:Nat):Int)-1=(i:Int) by omega]

theorem Board.encodeEdges_accepted (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D) :
    B.encodeEdges D∈B.accepted ind := by
  apply (B.accepted_iff ind _).mpr
  refine ⟨by simp [Board.encodeEdges],?_,?_⟩
  · intro i hi
    rw [B.encodeEdges_at D i hi,B.encodeEdges_before ind D hc i hi]
    have a:=B.traceKey_spec ind D hc ((i:Int)-1)
    have b:=B.traceKey_spec ind D hc (i:Int)
    unfold outgoing Board.phase
    apply (edge_legal (3*B.w) (B.mask i) (B.mask (i+1)) ind _ _ _ _
      (B.mask_bound _) (B.mask_bound _) a.1 a.2.1).mpr
    refine ⟨b.1,b.2.1,?_,?_⟩
    · rw [a.2.2,b.2.2]
      have L:=B.coverTrace_legal ind D hc (i:Int)
      rw [B.vertex_row i hi] at L
      by_cases next:i+1<3*B.h
      · have eq:(i:Int)+1=((i+1:Nat):Int) := by omega
        rw [eq,B.vertex_row (i+1) next] at L
        exact L
      · have e:(i:Int)+1=3*(B.h:Int) := by omega
        rw [e,B.vertex_row_out _ (Or.inr (by omega))] at L
        have z:B.mask (i+1)=0 := by simp [Board.mask,next]
        rw [z,bits_zero]
        exact L
    · have e : bits (3*B.w) (B.traceKey D (i:Int)).1=(B.coverTrace D (i:Int)).1 := congrArg Prod.fst b.2.2
      rw [e]
      simp
  · have hh:=B.positive
    rw [B.encodeEdges_at D (3*B.h-1) (by omega)]
    have b:=B.traceKey_spec ind D hc ((3*B.h-1:Nat):Int)
    have e:((3*B.h-1:Nat):Int)=3*(B.h:Int)-1 := by omega
    have l:=B.coverTrace_last ind D hc
    have z:bits (3*B.w) (B.traceKey D ((3*B.h-1:Nat):Int)).2=∅ := by
      rw [show bits (3*B.w) (B.traceKey D ((3*B.h-1:Nat):Int)).2 =
        (B.coverTrace D ((3*B.h-1:Nat):Int)).2 from congrArg Prod.snd b.2.2,e,l]
    exact bits_injective_bounded _ _ _ b.2.1 (Nat.two_pow_pos _) (by rw [z,bits_zero])

theorem Board.pathCover_encodeEdges (B : Board) (ind : Bool) (D : Finset Cell) (hc:B.cover ind D) :
    pathCover B.w B.h (B.encodeEdges D)=D := by
  ext p
  rcases p with ⟨x,y⟩
  unfold pathCover
  rw [assemble_mem]
  have sub:=hc.1
  constructor
  · rintro ⟨i,hi,rfl,hx⟩
    have b:=B.traceKey_spec ind D hc (i:Int)
    unfold pathRows at hx
    rw [B.encodeEdges_at D i hi] at hx
    change x∈bits (3*B.w) (B.traceKey D (i:Int)).1 at hx
    rw [show bits (3*B.w) (B.traceKey D (i:Int)).1=(B.coverTrace D (i:Int)).1 from congrArg Prod.fst b.2.2] at hx
    change x∈extended (3*B.h) (coverRows D) (i:Int) at hx
    rw [extended_mem,B.coverRows_assemble D sub] at hx
    exact hx
  · intro hx
    have z:=B.cover_vertical D sub (x,y) hx
    let i:=y.toNat
    have e:(i:Int)=y := by dsimp [i]; omega
    have hi:i<3*B.h := by dsimp [i]; omega
    refine ⟨i,hi,e,?_⟩
    have b:=B.traceKey_spec ind D hc (i:Int)
    unfold pathRows
    rw [B.encodeEdges_at D i hi]
    change x∈bits (3*B.w) (B.traceKey D (i:Int)).1
    rw [show bits (3*B.w) (B.traceKey D (i:Int)).1=(B.coverTrace D (i:Int)).1 from congrArg Prod.fst b.2.2]
    change x∈extended (3*B.h) (coverRows D) (i:Int)
    rw [extended_mem,B.coverRows_assemble D sub,e]
    exact hx

theorem Board.pathCover_inj (B : Board) (ind : Bool) (a b : List Edge)
    (ha:a∈B.accepted ind) (hb:b∈B.accepted ind)
    (eq:pathCover B.w B.h a=pathCover B.w B.h b) : a=b := by
  have va:valid (B.phases ind) (0,0) a := (walk_mem _ _ _).mp (List.mem_filter.mp ha).1
  have vb:valid (B.phases ind) (0,0) b := (walk_mem _ _ _).mp (List.mem_filter.mp hb).1
  apply valid_choice_inj _ _ _ _ va vb
  obtain ⟨la,sa,_⟩:=(B.accepted_iff ind a).mp ha
  obtain ⟨lb,sb,_⟩:=(B.accepted_iff ind b).mp hb
  have eqLen:(choices a).length=(choices b).length := by simp [choices,la,lb]
  apply List.ext_getElem eqLen
  intro i hi hi'
  have ai:i<3*B.h := by simpa [choices,la] using hi
  have aa:=B.key_bounds ind a sa i ai
  have bb:=B.key_bounds ind b sb i ai
  have ee:pathRows B.w a i=pathRows B.w b i := by
    unfold pathCover at eq
    have e:=congrArg (fun D=>rowOf D (i:Int)) eq
    simpa only [row_assemble _ _ _ ai] using e
  have mask:=bits_injective_bounded (3*B.w) _ _ aa.1 bb.1 ee
  have hA:i<a.length := by omega
  have hB:i<b.length := by omega
  unfold atEdge at mask
  rw [List.getElem?_eq_getElem hA,List.getElem?_eq_getElem hB] at mask
  simpa [choices] using mask

theorem Board.path_weight (B : Board) (ind : Bool) (es : List Edge)
    (ha:es∈B.accepted ind) :
    (es.map Prod.snd).sum=((pathCover B.w B.h es).card:Int) := by
  obtain ⟨len,steps,_⟩:=(B.accepted_iff ind es).mp ha
  rw [edge_sum,len]
  calc
    _ = ∑ i ∈ Finset.range (3*B.h),((pathRows B.w es i).card:Int) := by
      apply Finset.sum_congr rfl
      intro i hi
      have ii:=Finset.mem_range.mp hi
      have p:=B.before_bounds ind es steps i ii
      have e:=steps i ii
      have c:=((edge_legal (3*B.w) (B.mask i) (B.mask (i+1)) ind 0 _ _ _
        (B.mask_bound _) (B.mask_bound _) p.1 p.2).mp e).2.2.2
      change (atEdge es i).2 = ((pathRows B.w es i).card:Int)-0 at c
      simpa only [sub_zero] using c
    _ = _ := by
      unfold pathCover
      rw [assemble_card]
      have castSum (n : Nat) :
          (∑ i ∈ Finset.range n,((pathRows B.w es i).card:Int)) =
          ((∑ i ∈ Finset.range n,(pathRows B.w es i).card : Nat):Int) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
          omega
      exact castSum _

def Board.coverList (B : Board) (ind : Bool) : List (Finset Cell) :=
  (B.accepted ind).map (pathCover B.w B.h)

theorem Board.mem_coverList (B : Board) (ind : Bool) (D : Finset Cell) :
    D∈B.coverList ind ↔ B.cover ind D := by
  unfold Board.coverList
  rw [List.mem_map]
  constructor
  · rintro ⟨es,he,rfl⟩
    exact B.path_cover_valid ind es he
  · intro hc
    exact ⟨B.encodeEdges D,B.encodeEdges_accepted ind D hc,B.pathCover_encodeEdges ind D hc⟩

theorem Board.coverList_nodup (B : Board) (ind : Bool) :
    (B.coverList ind).Nodup := by
  unfold Board.coverList
  apply nodup_map_on _ _ (List.Nodup.filter _ (walk_nodup _ _))
  intro a ha b hb eq
  exact B.pathCover_inj ind a b ha hb eq

theorem Board.graph_score (B : Board) (ind : Bool) :
    B.eval ind=score ((B.coverList ind).map (fun D=>(D.card:Int))) := by
  rw [B.eval_histories]
  unfold Board.coverList
  rw [List.map_map]
  apply score_map_congr
  intro es he
  exact B.path_weight ind es he

open Classical in
noncomputable def Board.optimalSets (B : Board) (ind : Bool) (k : Int) : Finset (Finset Cell) :=
  B.vertexSet.powerset.filter (fun D=>B.cover ind D ∧ (D.card:Int)=k)

theorem Board.exactOptimum (B : Board) (ind : Bool) (k : Int) (n : Nat)
    (cert:B.eval ind=some (k,n)) :
    (∃ D : Finset Cell,B.cover ind D ∧ (D.card:Int)=k) ∧
    (∀ D : Finset Cell,B.cover ind D → k≤(D.card:Int)) ∧
    (B.optimalSets ind k).card=n := by
  classical
  let L:=B.coverList ind
  let weight:=fun D:Finset Cell=>(D.card:Int)
  have s:score (L.map weight)=some (k,n) := by rw [←B.graph_score ind]; exact cert
  have spec:=score_spec (L.map weight)
  rw [s] at spec
  obtain ⟨hm,hl,hcnt⟩:=spec
  refine ⟨?_,?_,?_⟩
  · obtain ⟨D,hd,he⟩:=List.mem_map.mp hm
    exact ⟨D,(B.mem_coverList ind D).mp hd,he⟩
  · intro D hd
    have mem:weight D∈L.map weight := List.mem_map.mpr ⟨D,(B.mem_coverList ind D).mpr hd,rfl⟩
    exact hl (weight D) mem
  · let test:=fun D:Finset Cell=>decide ((D.card:Int)=k)
    have hlen: (L.filter test).length=((L.map weight).filter (fun x=>x==k)).length := by
      have e : ∀ D : Finset Cell,(weight D==k)=test D := by
        intro D
        unfold weight test
        by_cases eq:(D.card:Int)=k <;> simp [eq]
      rw [List.filter_map]
      simp only [Function.comp_def,e,List.length_map]
    have nd:(L.filter test).Nodup := List.Nodup.filter _ (B.coverList_nodup ind)
    have eq:(L.filter test).toFinset = B.optimalSets ind k := by
      ext D
      rw [List.mem_toFinset,List.mem_filter,Board.optimalSets,Finset.mem_filter,Finset.mem_powerset,B.mem_coverList ind]
      simp only [test,decide_eq_true_eq]
      constructor
      · rintro ⟨h,c⟩
        exact ⟨h.1,h,c⟩
      · rintro ⟨_,h,c⟩
        exact ⟨h,c⟩
    rw [←eq,List.toFinset_card_of_nodup nd,hlen,←hcnt]

#print axioms Board.encodeEdges_accepted
#print axioms Board.pathCover_inj
#print axioms Board.graph_score
#print axioms Board.exactOptimum

/-- Exact algorithms must not silently return 'no solution' for a finite
    graph: a maximum independent subset is always dominating. -/
theorem Board.exists_cover (B : Board) (ind : Bool) :
    ∃ D : Finset Cell, B.cover ind D := by
  classical
  let S := B.vertexSet.powerset.filter independent
  have nonempty:S.Nonempty := by
    refine ⟨∅,?_⟩
    simp [S,independent]
  obtain ⟨D,hd,hmax⟩:=Finset.exists_max_image S Finset.card nonempty
  have sub:D⊆B.vertexSet := Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1
  have sep:independent D := (Finset.mem_filter.mp hd).2
  refine ⟨D,sub,?_,fun _=>sep⟩
  intro p hp
  by_contra no
  push_neg at no
  have np:p∉D := by
    intro h
    exact (no p h).1 rfl
  have Esub:insert p D⊆B.vertexSet := Finset.insert_subset_iff.mpr ⟨hp,sub⟩
  have Esep:independent (insert p D) := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with ea|haD
    · subst a
      rcases Finset.mem_insert.mp hb with eb|hbD
      · subst b
        unfold adjacent
        omega
      · exact (no b hbD).2
    · rcases Finset.mem_insert.mp hb with eb|hbD
      · subst b
        intro e
        apply (no a haD).2
        unfold adjacent at e ⊢
        tauto
      · exact sep a haD b hbD
  have em:insert p D∈S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Esub,Esep⟩
  have le:=hmax _ em
  rw [Finset.card_insert_of_notMem np] at le
  omega

theorem Board.eval_some (B : Board) (ind : Bool) : ∃ k n,B.eval ind=some (k,n) := by
  cases e:B.eval ind with
  | none =>
    obtain ⟨D,hd⟩:=B.exists_cover ind
    have spec:=score_spec ((B.coverList ind).map (fun D=>(D.card:Int)))
    rw [←B.graph_score ind,e] at spec
    have mem : (D.card:Int) ∈ (B.coverList ind).map (fun E=>(E.card:Int)) :=
      List.mem_map.mpr ⟨D,(B.mem_coverList ind D).mpr hd,rfl⟩
    have impossible : (D.card:Int)∈([]:List Int) := spec ▸ mem
    exact False.elim (List.not_mem_nil impossible)
  | some p =>
    exact ⟨p.1,p.2,by cases p; rfl⟩

theorem block_in_box (H : Finset Cell) (w h : Nat)
    (bounds : ∀ x y : Int,(x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (p : Cell) (hp:p∈block H) :
    0≤p.1 ∧ p.1<3*(w:Int) ∧ 0≤p.2 ∧ p.2<3*(h:Int) := by
  rcases p with ⟨x,y⟩
  have b:=bounds _ _ ((block_mem H x y).mp hp).1
  omega

/-- Construct the exact row mask with one finite recursion, rather than a
    classical choice or an exponential search through all masks. -/
def encodeMask : Nat → Finset Int → Nat
  | 0, _ => 0
  | W+1, R => (if (W:Int)∈R then 2^W else 0)+encodeMask W (R.erase (W:Int))

theorem encodeMask_spec (W : Nat) (R : Finset Int)
    (bound : ∀ x∈R,0≤x ∧ x<(W:Int)) :
    encodeMask W R<2^W ∧ bits W (encodeMask W R)=R := by
  induction W generalizing R with
  | zero =>
    have e:R=∅ := by
      ext x
      simp only [Finset.notMem_empty,iff_false]
      intro h
      have hb:=bound x h
      omega
    subst R
    exact ⟨by decide,by ext x; simp [encodeMask,bits_mem,bitAt]⟩
  | succ W ih =>
    let Q := R.erase (W:Int)
    have bq : ∀ x∈Q,0≤x ∧ x<(W:Int) := by
      intro x hx
      obtain ⟨ne,hm⟩:=Finset.mem_erase.mp hx
      have hb:=bound x hm
      omega
    obtain ⟨hm,he⟩:=ih Q bq
    let m:=encodeMask W Q
    change m<2^W at hm
    change bits W m=Q at he
    change ((if (W:Int)∈R then 2^W else 0)+m)<2^(W+1) ∧
      bits (W+1) ((if (W:Int)∈R then 2^W else 0)+m)=R
    by_cases top:(W:Int)∈R
    · simp only [top,if_true]
      refine ⟨by rw [Nat.pow_succ]; omega,?_⟩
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
    · simp only [top,if_false,zero_add]
      have hm':m<2^(W+1) := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨hm',?_⟩
      have eq:bits (W+1) m=bits W m := by
        ext x
        rw [bounded_bit_mem W m hm,bounded_bit_mem (W+1) m hm']
      rw [eq,he]
      exact Finset.erase_eq_of_notMem top

/-- The practical evaluator precomputes legal row masks and aggregates with
    the already verified trie. The proof uses the same phase semantics. -/
def applyFastPhases : List Phase → Plain → Plain
  | [], t => t
  | ph::ps, t => applyFastPhases ps (PerforatedGridProofStripPrecompute.optStep ph.width ph.row ph.next ph.ind ph.norm t)

theorem applyFastPhases_get (ps : List Phase) (a b : Plain)
    (eq:∀ q:Key,get a q=get b q) :
    ∀ q:Key,get (applyFastPhases ps a) q=get (applyPhases ps b) q := by
  induction ps generalizing a b with
  | nil => exact eq
  | cons ph ps ih =>
    rw [applyFastPhases,applyPhases]
    apply ih
    intro q
    rw [PerforatedGridProofStripPrecompute.optStep_eq]
    exact fastStep_congr _ _ _ _ _ _ _ eq q

def Board.fastEval (B : Board) (ind : Bool) : Score :=
  observe (applyFastPhases (B.phases ind) start)

theorem Board.fastEval_exact (B : Board) (ind : Bool) : B.fastEval ind=B.eval ind :=
  observe_get_eq _ _ (applyFastPhases_get (B.phases ind) start start (fun _=>rfl))

#print axioms encodeMask_spec
#print axioms Board.fastEval_exact

theorem rowCode_block (H : Finset Cell) (w h : Nat)
    (bounds : ∀ x y : Int,(x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (i : Nat) :
    encodeMask (3*w) (rowOf (block H) (i:Int))<2^(3*w) ∧
    bits (3*w) (encodeMask (3*w) (rowOf (block H) (i:Int)))=rowOf (block H) (i:Int) := by
  apply encodeMask_spec
  intro x hx
  have b:=block_in_box H w h bounds (x,i) ((rowOf_mem _ _ _).mp hx)
  exact ⟨b.1,by omega⟩

/-- All finite coarse masks inside a nonnegative box are representable;
    the executable evaluator takes actual mask values, not classical choices. -/
def fromMask (H : Finset Cell) (w h : Nat) (hh:0<h)
    (bounds : ∀ x y : Int,(x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)) : Board :=
  ⟨w,h,fun i=>encodeMask (3*w) (rowOf (block H) (i:Int)),
    fun i=>(rowCode_block H w h bounds i).1,hh⟩

theorem fromMask_vertices (H : Finset Cell) (w h : Nat) (hh:0<h)
    (bounds : ∀ x y : Int,(x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)) :
    (fromMask H w h hh bounds).vertexSet=block H := by
  let B:=fromMask H w h hh bounds
  have b : ∀ p∈block H,0≤p.2 ∧ p.2<((3*h:Nat):Int) := by
    intro p hp
    have q:=block_in_box H w h bounds p hp
    exact ⟨q.2.2.1,by omega⟩
  change assemble (3*h) (fun i=>bits (3*w) (B.mask i))=block H
  rw [←assemble_row (3*h) (block H) b]
  ext p
  rcases p with ⟨x,y⟩
  rw [assemble_mem,assemble_mem]
  constructor
  · rintro ⟨i,hi,rfl,hx⟩
    refine ⟨i,hi,rfl,?_⟩
    have e:bits (3*w) (B.mask i)=rowOf (block H) (i:Int) := by
      simp only [B,Board.mask,fromMask,hi,if_true]
      exact (rowCode_block H w h bounds i).2
    rwa [e] at hx
  · rintro ⟨i,hi,rfl,hx⟩
    refine ⟨i,hi,rfl,?_⟩
    have e:bits (3*w) (B.mask i)=rowOf (block H) (i:Int) := by
      simp only [B,Board.mask,fromMask,hi,if_true]
      exact (rowCode_block H w h bounds i).2
    rwa [e]

#print axioms Board.exists_cover
#print axioms Board.eval_some
#print axioms fromMask_vertices

open Classical in
/-- Direct original-graph statement, including exact number of minimizing
    subsets. No hypothesis on frame, connectedness, extrema or hole pattern. -/
noncomputable def maskOptima (H : Finset Cell) (ind : Bool) (k : Int) : Finset (Finset Cell) :=
  (block H).powerset.filter (fun D=>dominatesMask H D ∧ (ind=true → independent D) ∧ (D.card:Int)=k)

theorem maskExact (H : Finset Cell) (w h : Nat) (hh:0<h)
    (bounds : ∀ x y : Int,(x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)) (ind : Bool) :
    ∃ k n, (fromMask H w h hh bounds).fastEval ind=some (k,n) ∧
      (∃ D : Finset Cell,D⊆block H ∧ dominatesMask H D ∧ (ind=true → independent D) ∧ (D.card:Int)=k) ∧
      (∀ D : Finset Cell,D⊆block H → dominatesMask H D → (ind=true → independent D) → k≤(D.card:Int)) ∧
      (maskOptima H ind k).card=n := by
  classical
  let B:=fromMask H w h hh bounds
  have v:B.vertexSet=block H := fromMask_vertices H w h hh bounds
  obtain ⟨k,n,cert⟩:=B.eval_some ind
  obtain ⟨ex,lo,cnt⟩:=B.exactOptimum ind k n cert
  refine ⟨k,n,(B.fastEval_exact ind).trans cert,?_,?_,?_⟩
  · obtain ⟨D,hd,he⟩:=ex
    unfold Board.cover at hd
    rw [v] at hd
    exact ⟨D,hd.1,hd.2.1,hd.2.2,he⟩
  · intro D hs hd hi
    apply lo D
    unfold Board.cover
    rw [v]
    exact ⟨hs,hd,hi⟩
  · have e:B.optimalSets ind k=maskOptima H ind k := by
      ext D
      simp only [Board.optimalSets,maskOptima,Finset.mem_filter,Finset.mem_powerset,Board.cover,v]
      change (D⊆block H ∧ (D⊆block H ∧ dominatesMask H D ∧ (ind=true → independent D)) ∧ (D.card:Int)=k) ↔
        (D⊆block H ∧ dominatesMask H D ∧ (ind=true → independent D) ∧ (D.card:Int)=k)
      tauto
    rw [←e]
    exact cnt

#print axioms maskExact

end PerforatedGridProofMaskTransfer

end
