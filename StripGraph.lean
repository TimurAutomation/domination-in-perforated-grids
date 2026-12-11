module

public import StripIndex

@[expose] public section

namespace PerforatedGridProofStripGraph
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripDP PerforatedGridProofStripBridge PerforatedGridProofStripTrace PerforatedGridProofStripBits PerforatedGridProofStripHistory PerforatedGridProofStripIndex PerforatedGridProofStripEdgeProof PerforatedGridProofStripTable

def vertices (w h : Nat) : Finset Cell :=
  assemble (3*h) (fun i=>bits (3*w) (rowMask w i))

theorem fullMask_bound (w : Nat) : fullMask w<2^(3*w) := by
  unfold fullMask
  have h:=Nat.two_pow_pos (3*w)
  omega

theorem rowMask_bound (w i : Nat) : rowMask w i<2^(3*w) := by
  unfold rowMask
  split
  · exact midMask_bound w
  · exact fullMask_bound w

theorem bits_zero (W : Nat) : bits W 0=∅ := by
  ext x
  simp [bits_mem,bitAt]

theorem rowMask_mem (w i : Nat) (x : Int) :
    x∈bits (3*w) (rowMask w i) ↔
      0≤x ∧ x<3*(w:Int) ∧ ¬(x%3=1 ∧ i%3=1) := by
  rw [bits_mem]
  by_cases hx:0≤x
  · have z:(x.toNat:Int)=x := by omega
    have cast : ((x.toNat%3:Nat):Int)=x%3 := by omega
    by_cases e:i%3=1
    · unfold rowMask
      rw [if_pos e]
      simp only [bitAt,if_neg (show ¬x<0 by omega),midMask_bit]
      omega
    · unfold rowMask
      simp only [if_neg e,bitAt,if_neg (show ¬x<0 by omega),fullMask_bit,decide_eq_true_eq]
      omega
  · have no:x<0 := by omega
    simp [hx]

theorem vertices_mem (w h : Nat) (x y : Int) :
    (x,y)∈vertices w h ↔ 0≤x ∧ x<3*(w:Int) ∧ 0≤y ∧ y<3*(h:Int) ∧
      ¬(x%3=1 ∧ y%3=1) := by
  unfold vertices
  rw [assemble_mem]
  constructor
  · rintro ⟨i,hi,rfl,hx⟩
    have e:=(rowMask_mem w i x).mp hx
    exact ⟨e.1,e.2.1,by omega,by omega,by omega⟩
  · rintro ⟨a,b,c,d,e⟩
    have hy:(y.toNat:Int)=y := by omega
    refine ⟨y.toNat,by omega,hy,?_⟩
    apply (rowMask_mem w y.toNat x).mpr
    exact ⟨a,b,by omega⟩

theorem vertices_original (H : Finset Cell) (w h : Nat)
    (bounds : ∀ x y : Int, (x,y)∈H ↔ 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)) :
    vertices w h=block H := by
  ext p
  rcases p with ⟨x,y⟩
  rw [vertices_mem,full_row_shape_any H w h bounds]

theorem vertices_row (w h i : Nat) (hi:i<3*h) :
    rowOf (vertices w h) (i:Int)=bits (3*w) (rowMask w i) :=
  row_assemble _ _ _ hi

theorem vertices_row_out (w h : Nat) (y : Int) (out:y<0 ∨ 3*(h:Int)≤y) :
    rowOf (vertices w h) y=∅ := by
  ext x
  simp only [rowOf_mem,Finset.notMem_empty,iff_false]
  intro m
  have v:=(vertices_mem w h x y).mp m
  omega

def pathRows (w : Nat) (es : List Edge) (i : Nat) : Row :=
  bits (3*w) (atEdge es i).1.1

def pathCover (w h : Nat) (es : List Edge) : Finset Cell :=
  assemble (3*h) (pathRows w es)

def pathState (w h : Nat) (es : List Edge) (y : Int) : RowState :=
  if 0≤y ∧ y<3*(h:Int) then
    (bits (3*w) (atEdge es y.toNat).1.1,bits (3*w) (atEdge es y.toNat).1.2)
  else (∅,∅)

theorem pathState_inside (w h : Nat) (es : List Edge) (i : Nat) (hi:i<3*h) :
    pathState w h es (i:Int)=
      (bits (3*w) (atEdge es i).1.1,bits (3*w) (atEdge es i).1.2) := by
  unfold pathState
  simp [show (i:Int)<3*(h:Int) by omega]

theorem pathState_out (w h : Nat) (es : List Edge) (y : Int) (out:y<0 ∨ 3*(h:Int)≤y) :
    pathState w h es y=(∅,∅) := by
  unfold pathState
  rw [if_neg (by omega)]

theorem pathState_chosen (w h : Nat) (es : List Edge) (y : Int) :
    (pathState w h es y).1=extended (3*h) (pathRows w es) y := by
  unfold pathState extended pathRows
  have e : ((3*h:Nat):Int)=3*(h:Int) := by omega
  rw [e]
  split <;> rfl

theorem before_bits (w h : Nat) (es : List Edge) (i : Nat) (hi:i<3*h) :
    pathState w h es ((i:Int)-1)=
      (bits (3*w) (before (0,0) es i).1,bits (3*w) (before (0,0) es i).2) := by
  cases i with
  | zero =>
    rw [show ((0:Nat):Int)-1=(-1:Int) by decide,
      pathState_out w h es (-1) (Or.inl (by decide))]
    simp [before,bits_zero]
  | succ i =>
    have e:((i+1:Nat):Int)-1=(i:Int) := by omega
    rw [e,pathState_inside w h es i (by omega)]
    simp [before]

theorem key_bounds (w : Nat) (ind : Bool) (h : Nat) (es : List Edge)
    (steps : ∀ i<3*h,atEdge es i∈outgoing (phaseAt w ind i) (before (0,0) es i)) :
    ∀ i<3*h,(atEdge es i).1.1<2^(3*w) ∧ (atEdge es i).1.2<2^(3*w) := by
  intro i hi
  induction i with
  | zero =>
    have e:=steps 0 hi
    have z: (0:Nat)<2^(3*w) := Nat.two_pow_pos _
    exact ⟨((edge_legal (3*w) (rowMask w 0) (rowMask w 1) ind _ (0,0)
      (atEdge es 0).1 (atEdge es 0).2 (rowMask_bound w _) (rowMask_bound w _) z z).mp e).1,
      ((edge_legal (3*w) (rowMask w 0) (rowMask w 1) ind _ (0,0)
      (atEdge es 0).1 (atEdge es 0).2 (rowMask_bound w _) (rowMask_bound w _) z z).mp e).2.1⟩
  | succ i ih =>
    have e:=steps (i+1) hi
    have z:=ih (by omega)
    have e':(atEdge es (i+1))∈edges (3*w) (rowMask w (i+1)) (rowMask w (i+1+1)) ind
        (if (i+1)%3=2 then (2*w:Int) else 0) (atEdge es i).1 := by
      simpa [outgoing,phaseAt,before] using e
    have k:=(edge_legal _ _ _ ind _ _ _ _ (rowMask_bound w _) (rowMask_bound w _) z.1 z.2).mp e'
    exact ⟨k.1,k.2.1⟩

theorem before_bounds (w : Nat) (ind : Bool) (h : Nat) (es : List Edge)
    (steps : ∀ i<3*h,atEdge es i∈outgoing (phaseAt w ind i) (before (0,0) es i))
    (i : Nat) (hi:i<3*h) :
    (before (0,0) es i).1<2^(3*w) ∧ (before (0,0) es i).2<2^(3*w) := by
  cases i with
  | zero => exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  | succ i =>
    simpa [before] using key_bounds w ind h es steps i (by omega)

theorem last_state_pending (w h : Nat) (es : List Edge) (hh:0<h)
    (last:(atEdge es (3*h-1)).1.2=0) :
    (pathState w h es (3*(h:Int)-1)).2=∅ := by
  have e:((3*h-1:Nat):Int)=3*(h:Int)-1 := by omega
  rw [←e,pathState_inside w h es (3*h-1) (by omega),last,bits_zero]

theorem path_legal (w : Nat) (ind : Bool) (h : Nat) (es : List Edge) (hh:0<h)
    (acc:es∈acceptedHistory w ind h) :
    ∀ y : Int, legal (rowOf (vertices w h) y) (rowOf (vertices w h) (y+1)) ind
      (pathState w h es (y-1)) (pathState w h es y) := by
  obtain ⟨len,steps,last⟩:=(accepted_iff w ind h es hh).mp acc
  intro y
  by_cases inside:0≤y ∧ y<3*(h:Int)
  · let i:=y.toNat
    have ie:(i:Int)=y := by dsimp [i]; omega
    have hi:i<3*h := by dsimp [i]; omega
    have p:=before_bounds w ind h es steps i hi
    have e:=steps i hi
    have e': (atEdge es i)∈edges (3*w) (rowMask w i) (rowMask w (i+1)) ind
      (if i%3=2 then (2*w:Int) else 0) (before (0,0) es i) := e
    have L:=((edge_legal _ _ _ ind _ _ _ _ (rowMask_bound w _) (rowMask_bound w _) p.1 p.2).mp e').2.2.1
    rw [←ie,vertices_row w h i hi,before_bits w h es i hi,pathState_inside w h es i hi]
    by_cases next:i+1<3*h
    · have eq: (i:Int)+1=((i+1:Nat):Int) := by omega
      rw [eq,vertices_row w h (i+1) next]
      exact L
    · have eq:i=3*h-1 := by omega
      have yy:(i:Int)+1=3*(h:Int) := by omega
      rw [yy,vertices_row_out w h _ (Or.inr (by omega))]
      have zero:(atEdge es i).1.2=0 := by rw [eq,last]
      exact ⟨L.1,L.2.1,L.2.2.1,L.2.2.2.1,by simp [zero,bits_zero]⟩
  · have curr:=pathState_out w h es y (by omega)
    have row:=vertices_row_out w h y (by omega)
    have prev:(pathState w h es (y-1)).2=∅ := by
      by_cases e:y=3*(h:Int)
      · rw [e]
        exact last_state_pending w h es hh last
      · rw [pathState_out w h es (y-1) (by omega)]
    rw [curr,row]
    unfold legal
    simp [prev,pendingRow]

theorem path_cover_valid (w : Nat) (ind : Bool) (h : Nat) (es : List Edge) (hh:0<h)
    (acc:es∈acceptedHistory w ind h) :
    pathCover w h es⊆vertices w h ∧
    (∀ p∈vertices w h,∃ q∈pathCover w h es,p=q ∨ adjacent p q) ∧
    (ind=true → independent (pathCover w h es)) := by
  have L:=path_legal w ind h es hh acc
  have e:=trace_unique (3*h) (vertices w h) (pathRows w es) ind
    (pathState w h es) (pathState_chosen w h es) L
  rw [e] at L
  exact (graph_trace_exact _ _ _ _).mp L

#print axioms vertices_original
#print axioms path_legal
#print axioms path_cover_valid
end PerforatedGridProofStripGraph

end
