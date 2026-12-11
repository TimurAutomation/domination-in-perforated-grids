module

public import StripGraph
public import Init.Data.List.OfFn

@[expose] public section

namespace PerforatedGridProofStripInverse
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripDP PerforatedGridProofStripBridge PerforatedGridProofStripTrace PerforatedGridProofStripBits PerforatedGridProofStripHistory PerforatedGridProofStripIndex PerforatedGridProofStripEdgeProof PerforatedGridProofStripGraph PerforatedGridProofStripTable

def isCover (w h : Nat) (ind : Bool) (D : Finset Cell) : Prop :=
  D⊆vertices w h ∧ (∀ p∈vertices w h,∃ q∈D,p=q ∨ adjacent p q) ∧
  (ind=true → independent D)

theorem cover_vertical (w h : Nat) (D : Finset Cell) (sub:D⊆vertices w h) :
    ∀ p∈D,0≤p.2 ∧ p.2<((3*h:Nat):Int) := by
  rintro ⟨x,y⟩ hp
  have e:=(vertices_mem w h x y).mp (sub hp)
  exact ⟨e.2.2.1,by omega⟩

def coverRows (D : Finset Cell) (i : Nat) : Row := rowOf D (i:Int)

def coverState (w h : Nat) (D : Finset Cell) (y : Int) : RowState :=
  trace (3*h) (vertices w h) (coverRows D) y

theorem coverRows_assemble (w h : Nat) (D : Finset Cell) (sub:D⊆vertices w h) :
    assemble (3*h) (coverRows D)=D :=
  assemble_row _ _ (cover_vertical w h D sub)

theorem coverState_legal (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D) :
    ∀ y : Int,legal (rowOf (vertices w h) y) (rowOf (vertices w h) (y+1)) ind
      (coverState w h D (y-1)) (coverState w h D y) := by
  apply (graph_trace_exact _ _ _ _).mpr
  rw [coverRows_assemble w h D hc.1]
  exact hc

theorem coverState_out (w h : Nat) (D : Finset Cell) (y : Int)
    (out:y<0 ∨ 3*(h:Int)≤y) :
    coverState w h D y=(∅,∅) := by
  exact trace_outside _ _ _ (cover_vertical w h _ (Finset.Subset.refl _)) y (by omega)

theorem coverState_last (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D) :
    (coverState w h D (3*(h:Int)-1)).2=∅ := by
  have adm:admissible (3*h) (vertices w h) (coverRows D) ind :=
    (trace_exact _ _ _ _).mpr (coverState_legal w h ind D hc)
  have e:((3*h:Nat):Int)-1=3*(h:Int)-1 := by omega
  rw [←e]
  exact last_pending_empty _ _ _ _ (cover_vertical w h _ (Finset.Subset.refl _)) adm

theorem coverState_bounds (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D) (y : Int) :
    (∀ x∈(coverState w h D y).1,0≤x ∧ x<(3*w:Nat)) ∧
    (∀ x∈(coverState w h D y).2,0≤x ∧ x<(3*w:Nat)) := by
  have L:=coverState_legal w h ind D hc y
  constructor
  · intro x hx
    have v:=(vertices_mem w h x y).mp ((rowOf_mem _ _ _).mp (L.1 hx))
    exact ⟨v.1,by omega⟩
  · intro x hx
    have m:(x,y)∈vertices w h := (rowOf_mem _ _ _).mp
      ((pendingRow_mem _ _ _ _).mp hx).1
    have v:=(vertices_mem w h x y).mp m
    exact ⟨v.1,by omega⟩

noncomputable def rowCode (W : Nat) (R : Row) : Nat := by
  classical
  exact if h:∃ m<2^W,bits W m=R then Classical.choose h else 0

theorem rowCode_spec (W : Nat) (R : Row) (bound:∀ x∈R,0≤x ∧ x<(W:Int)) :
    rowCode W R<2^W ∧ bits W (rowCode W R)=R := by
  classical
  unfold rowCode
  have e:=bits_surjective_bounded W R bound
  rw [dif_pos e]
  exact Classical.choose_spec e

noncomputable def coverKey (w h : Nat) (D : Finset Cell) (y : Int) : Key :=
  (rowCode (3*w) (coverState w h D y).1,rowCode (3*w) (coverState w h D y).2)

theorem coverKey_spec (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D) (y : Int) :
    (coverKey w h D y).1<2^(3*w) ∧ (coverKey w h D y).2<2^(3*w) ∧
    (bits (3*w) (coverKey w h D y).1,bits (3*w) (coverKey w h D y).2)=coverState w h D y := by
  obtain ⟨a,b⟩:=coverState_bounds w h ind D hc y
  have ha:=rowCode_spec (3*w) (coverState w h D y).1 a
  have hb:=rowCode_spec (3*w) (coverState w h D y).2 b
  exact ⟨ha.1,hb.1,Prod.ext ha.2 hb.2⟩

theorem coverKey_out (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D)
    (y : Int) (out:y<0 ∨ 3*(h:Int)≤y) :
    coverKey w h D y=(0,0) := by
  have hkey:=coverKey_spec w h ind D hc y
  rw [coverState_out w h D y out] at hkey
  apply Prod.ext
  · apply bits_injective_bounded (3*w) _ _ hkey.1 (Nat.two_pow_pos _)
    rw [bits_zero]
    exact congrArg Prod.fst hkey.2.2
  · apply bits_injective_bounded (3*w) _ _ hkey.2.1 (Nat.two_pow_pos _)
    rw [bits_zero]
    exact congrArg Prod.snd hkey.2.2

noncomputable def coverEdges (w h : Nat) (ind : Bool) (D : Finset Cell) : List Edge :=
  List.ofFn (fun i:Fin (3*h)=>
    (coverKey w h D (i.val:Int),((coverState w h D (i.val:Int)).1.card:Int)-(phaseAt w ind i.val).norm))

theorem coverEdges_at (w h : Nat) (ind : Bool) (D : Finset Cell) (i : Nat) (hi:i<3*h) :
    atEdge (coverEdges w h ind D) i =
      (coverKey w h D (i:Int),((coverState w h D (i:Int)).1.card:Int)-(phaseAt w ind i).norm) := by
  unfold atEdge coverEdges
  rw [List.getElem?_ofFn,dif_pos hi]
  rfl

theorem coverEdges_before (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D)
    (i : Nat) (hi:i<3*h) :
    before (0,0) (coverEdges w h ind D) i=coverKey w h D ((i:Int)-1) := by
  cases i with
  | zero =>
    change (0,0)=coverKey w h D (-1)
    exact (coverKey_out w h ind D hc _ (Or.inl (by decide))).symm
  | succ i =>
    unfold before
    rw [if_neg (by omega : i+1≠0)]
    simp only [Nat.add_sub_cancel]
    rw [coverEdges_at w h ind D i (by omega)]
    change coverKey w h D (i:Int)=coverKey w h D (((i+1:Nat):Int)-1)
    rw [show ((i+1:Nat):Int)-1=(i:Int) by omega]

theorem coverEdges_accepted (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D) (hh:0<h) :
    coverEdges w h ind D∈acceptedHistory w ind h := by
  apply (accepted_iff w ind h _ hh).mpr
  refine ⟨by simp [coverEdges],?_,?_⟩
  · intro i hi
    rw [coverEdges_at w h ind D i hi,coverEdges_before w h ind D hc i hi]
    have a:=coverKey_spec w h ind D hc ((i:Int)-1)
    have b:=coverKey_spec w h ind D hc (i:Int)
    unfold outgoing phaseAt
    apply (edge_legal (3*w) (rowMask w i) (rowMask w (i+1)) ind _ _ _ _
      (rowMask_bound w _) (rowMask_bound w _) a.1 a.2.1).mpr
    refine ⟨b.1,b.2.1,?_,?_⟩
    · rw [a.2.2,b.2.2]
      have L:=coverState_legal w h ind D hc (i:Int)
      rw [vertices_row w h i hi] at L
      by_cases next:i+1<3*h
      · have eq:(i:Int)+1=((i+1:Nat):Int) := by omega
        rw [eq,vertices_row w h (i+1) next] at L
        exact L
      · have e:(i:Int)+1=3*(h:Int) := by omega
        rw [e,vertices_row_out w h _ (Or.inr (by omega))] at L
        exact ⟨L.1,L.2.1,L.2.2.1,L.2.2.2.1,
          fun x hx=>False.elim (Finset.notMem_empty x (L.2.2.2.2 hx))⟩
    · have e : bits (3*w) (coverKey w h D (i:Int)).1=(coverState w h D (i:Int)).1 := congrArg Prod.fst b.2.2
      rw [e]
  · rw [coverEdges_at w h ind D (3*h-1) (by omega)]
    have b:=coverKey_spec w h ind D hc ((3*h-1:Nat):Int)
    have e:((3*h-1:Nat):Int)=3*(h:Int)-1 := by omega
    have l:=coverState_last w h ind D hc
    have z:bits (3*w) (coverKey w h D ((3*h-1:Nat):Int)).2=∅ := by
      rw [show bits (3*w) (coverKey w h D ((3*h-1:Nat):Int)).2 =
        (coverState w h D ((3*h-1:Nat):Int)).2 from congrArg Prod.snd b.2.2,e,l]
    exact bits_injective_bounded _ _ _ b.2.1 (Nat.two_pow_pos _) (by rw [z,bits_zero])

theorem pathCover_coverEdges (w h : Nat) (ind : Bool) (D : Finset Cell) (hc:isCover w h ind D) :
    pathCover w h (coverEdges w h ind D)=D := by
  ext p
  rcases p with ⟨x,y⟩
  unfold pathCover
  rw [assemble_mem]
  have sub:=hc.1
  constructor
  · rintro ⟨i,hi,rfl,hx⟩
    have b:=coverKey_spec w h ind D hc (i:Int)
    unfold pathRows at hx
    rw [coverEdges_at w h ind D i hi] at hx
    change x∈bits (3*w) (coverKey w h D (i:Int)).1 at hx
    rw [show bits (3*w) (coverKey w h D (i:Int)).1=(coverState w h D (i:Int)).1 from congrArg Prod.fst b.2.2] at hx
    change x∈extended (3*h) (coverRows D) (i:Int) at hx
    rw [extended_mem,coverRows_assemble w h D sub] at hx
    exact hx
  · intro hx
    have z:=cover_vertical w h D sub (x,y) hx
    let i:=y.toNat
    have e:(i:Int)=y := by dsimp [i]; omega
    have hi:i<3*h := by dsimp [i]; omega
    refine ⟨i,hi,e,?_⟩
    have b:=coverKey_spec w h ind D hc (i:Int)
    unfold pathRows
    rw [coverEdges_at w h ind D i hi]
    change x∈bits (3*w) (coverKey w h D (i:Int)).1
    rw [show bits (3*w) (coverKey w h D (i:Int)).1=(coverState w h D (i:Int)).1 from congrArg Prod.fst b.2.2]
    change x∈extended (3*h) (coverRows D) (i:Int)
    rw [extended_mem,coverRows_assemble w h D sub,e]
    exact hx

theorem pathCover_inj (w h : Nat) (ind : Bool) (a b : List Edge)
    (ha:a∈acceptedHistory w ind h) (hb:b∈acceptedHistory w ind h) (hh:0<h)
    (eq:pathCover w h a=pathCover w h b) : a=b := by
  have va:valid (schedule w ind h) (0,0) a := (walk_mem _ _ _).mp (List.mem_filter.mp ha).1
  have vb:valid (schedule w ind h) (0,0) b := (walk_mem _ _ _).mp (List.mem_filter.mp hb).1
  apply valid_choice_inj _ _ _ _ va vb
  obtain ⟨la,sa,_⟩:=(accepted_iff w ind h a hh).mp ha
  obtain ⟨lb,sb,_⟩:=(accepted_iff w ind h b hh).mp hb
  have eqLen:(choices a).length=(choices b).length := by simp [choices,la,lb]
  apply List.ext_getElem eqLen
  intro i hi hi'
  have ai:i<3*h := by simpa [choices,la] using hi
  have aa:=key_bounds w ind h a sa i ai
  have bb:=key_bounds w ind h b sb i ai
  have ee:pathRows w a i=pathRows w b i := by
    unfold pathCover at eq
    have e:=congrArg (fun D=>rowOf D (i:Int)) eq
    simpa only [row_assemble _ _ _ ai] using e
  have mask:=bits_injective_bounded (3*w) _ _ aa.1 bb.1 ee
  have hA:i<a.length := by omega
  have hB:i<b.length := by omega
  unfold atEdge at mask
  rw [List.getElem?_eq_getElem hA,List.getElem?_eq_getElem hB] at mask
  simpa [choices] using mask

#print axioms coverEdges_accepted
#print axioms pathCover_coverEdges
#print axioms pathCover_inj
end PerforatedGridProofStripInverse

end
