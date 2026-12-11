module

public import Frontier

@[expose] public section

namespace PerforatedGridProofCounting
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier

/-- Independence bounds the two selection bits across a fine edge. -/
theorem sel_adjacent_cap (D : Finset Cell) (hi : independent D)
    (x y u v : Int) (ha : adjacent (x,y) (u,v)) :
    sel D x y+sel D u v≤1 := by
  by_cases hp : (x,y)∈D
  · by_cases hq : (u,v)∈D
    · exact False.elim (hi _ hp _ hq ha)
    · rw [sel_of_mem _ _ _ hp,sel_zero _ _ _ hq]
  · rw [sel_zero _ _ _ hp]
    have hb:=sel_le_one D u v
    omega

/-- With exact port coverage and independence, each facing corner pair has
    sum 1 minus the shared active-edge bit, separately at both ends. -/
theorem independent_horizontal_face (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (hi : independent D)
    (x y : Int) (ha : (x,y)∈H) (hb : (x+1,y)∈H) :
    sel D (3*x+2) (3*y)+sel D (3*x+3) (3*y)+hEdge D x y=1 ∧
    sel D (3*x+2) (3*y+2)+sel D (3*x+3) (3*y+2)+hEdge D x y=1 := by
  have e1:=(four_port_equations H D hs hu x y ha).2.1
  have e2:=(four_port_equations H D hs hu (x+1) y hb).2.2.2
  have hx : 3*(x+1)=3*x+3 := by omega
  have ex : x+1-1=x := by omega
  simp only [hx,ex] at e2
  have c1:=sel_adjacent_cap D hi (3*x+2) (3*y) (3*x+3) (3*y)
    (by simp [adjacent]; omega)
  have c2:=sel_adjacent_cap D hi (3*x+2) (3*y+2) (3*x+3) (3*y+2)
    (by simp [adjacent]; omega)
  omega

theorem independent_vertical_face (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (hi : independent D)
    (x y : Int) (ha : (x,y)∈H) (hb : (x,y+1)∈H) :
    sel D (3*x) (3*y+2)+sel D (3*x) (3*y+3)+vEdge D x y=1 ∧
    sel D (3*x+2) (3*y+2)+sel D (3*x+2) (3*y+3)+vEdge D x y=1 := by
  have e1:=(four_port_equations H D hs hu x y ha).2.2.1
  have e2:=(four_port_equations H D hs hu x (y+1) hb).1
  have hy : 3*(y+1)=3*y+3 := by omega
  have ey : y+1-1=y := by omega
  simp only [hy,ey] at e2
  have c1:=sel_adjacent_cap D hi (3*x) (3*y+2) (3*x) (3*y+3)
    (by simp [adjacent]; omega)
  have c2:=sel_adjacent_cap D hi (3*x+2) (3*y+2) (3*x+2) (3*y+3)
    (by simp [adjacent]; omega)
  omega

/-- Full coarse faces have even active-edge parity in any independent
    dominating set with unique port coverage. No assumption on total size. -/
theorem independent_face_even (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (hi : independent D)
    (x y : Int) (ha : (x,y)∈H) (hb : (x+1,y)∈H)
    (hc : (x+1,y+1)∈H) (he : (x,y+1)∈H) :
    (hEdge D x y+hEdge D x (y+1)+vEdge D x y+vEdge D (x+1) y)%2=0 := by
  have t:=(independent_horizontal_face H D hs hu hi x y ha hb).2
  have b:=(independent_horizontal_face H D hs hu hi x (y+1) he hc).1
  have l:=(independent_vertical_face H D hs hu hi x y ha he).2
  have r:=(independent_vertical_face H D hs hu hi (x+1) y hb hc).1
  have hx : 3*(x+1)=3*x+3 := by omega
  have hy : 3*(y+1)=3*y+3 := by omega
  simp only [hx,hy] at b r
  omega

#print axioms independent_horizontal_face
#print axioms independent_vertical_face
#print axioms independent_face_even

/-- Given boundary horizontal bits, top horizontal bits, and top vertical
    bits, even face parity and per-block balance uniquely determine all rows. -/
theorem routing_rows_unique (w h : Int) (A B C E : Int → Int → Nat)
    (r : Routing w h A B) (s : Routing w h C E)
    (pa : ∀ x y, 0≤x → x+1<w → 0≤y → y+1<h →
      (A x y+A x (y+1)+B x y+B (x+1) y)%2=0)
    (pc : ∀ x y, 0≤x → x+1<w → 0≤y → y+1<h →
      (C x y+C x (y+1)+E x y+E (x+1) y)%2=0)
    (left : ∀ y, 0≤y → y<h → A (-1) y=C (-1) y)
    (right : ∀ y, 0≤y → y<h → A (w-1) y=C (w-1) y)
    (top : ∀ x, 0≤x → x+1<w → A x 0=C x 0)
    (n : Nat) (hn : (n:Int)<h) :
    (∀ x, -1≤x → x<w → A x (n:Int)=C x (n:Int)) ∧
    (∀ x, 0≤x → x<w → B x (n:Int)=E x (n:Int)) := by
  induction n with
  | zero =>
    have hh : ∀ x, -1≤x → x<w → A x 0=C x 0 := by
      intro x hx hx'
      by_cases hl : x= -1
      · rw [hl]; exact left 0 (by omega) (by omega)
      by_cases hr : x=w-1
      · rw [hr]; exact right 0 (by omega) (by omega)
      exact top x (by omega) (by omega)
    constructor
    · exact hh
    · intro x hx hx'
      have a:=r.balance x 0 hx hx' (by omega) (by omega)
      have b:=s.balance x 0 hx hx' (by omega) (by omega)
      have e1:=hh (x-1) (by omega) (by omega)
      have e2:=hh x (by omega) hx'
      have e3:=r.north x hx hx'
      have e4:=s.north x hx hx'
      have he : (0:Int)-1= -1 := by decide
      rw [he] at a b
      change B x 0=E x 0
      omega
  | succ n ih =>
    obtain ⟨hh,hv⟩:=ih (by omega)
    have eq : ∀ x, -1≤x → x<w → A x ((n:Int)+1)=C x ((n:Int)+1) := by
      intro x hx hx'
      by_cases hl : x= -1
      · rw [hl]; exact left _ (by omega) (by omega)
      by_cases hr : x=w-1
      · rw [hr]; exact right _ (by omega) (by omega)
      have p:=pa x (n:Int) (by omega) (by omega) (by omega) (by omega)
      have q:=pc x (n:Int) (by omega) (by omega) (by omega) (by omega)
      have e1:=hh x hx hx'
      have e2:=hv x (by omega) hx'
      have e3:=hv (x+1) (by omega) (by omega)
      have b1:=r.hbit x ((n:Int)+1)
      have b2:=s.hbit x ((n:Int)+1)
      omega
    constructor
    · simpa using eq
    · intro x hx hx'
      have a:=r.balance x ((n:Int)+1) hx hx' (by omega) (by omega)
      have b:=s.balance x ((n:Int)+1) hx hx' (by omega) (by omega)
      have e1:=eq (x-1) (by omega) (by omega)
      have e2:=eq x (by omega) hx'
      have e3:=hv x hx hx'
      have he : (n:Int)+1-1=(n:Int) := by omega
      rw [he] at a b
      have res : B x ((n:Int)+1)=E x ((n:Int)+1) := by omega
      simpa using res

#print axioms routing_rows_unique

/-- The upper boundary has no active interior horizontal interface
    when all north stubs are zero. This does not require independence. -/
theorem top_row_zero (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (R : Routing (w:Int) (h:Int) (hEdge D) (vEdge D))
    (x : Int) (hx : 0≤x) (hx' : x+1<(w:Int)) :
    hEdge D x 0=0 := by
  have ht:=F.tall
  have a:=F.border x 0 hx (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl)))
  have b:=F.border (x+1) 0 (by omega) hx' (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl)))
  have ea:=(four_port_equations H D hs hu x 0 a).2.1
  have eb:=(four_port_equations H D hs hu (x+1) 0 b).2.2.2
  have da:=fine_dom_count H D hd _ _ (coarse_corner H x 0 a 2 0 (by decide) (by decide))
  have db:=fine_dom_count H D hd _ _ (coarse_corner H (x+1) 0 b 0 0 (by decide) (by decide))
  have na:=R.north x hx (by omega)
  have nb:=R.north (x+1) (by omega) hx'
  have outside : ∀ u : Int, sel D u (-1)=0 := by
    intro u
    apply sel_zero
    intro hm
    have hv:=frame_bounds H w h F _ _ (hs hm)
    omega
  have za:=outside (3*x+2)
  have zb:=outside (3*x+3)
  have ex : 3*(x+1)=3*x+3 := by omega
  have e1 : x+1-1=x := by omega
  have e2 : 3*x+2-1=3*x+1 := by omega
  have e3 : 3*x+2+1=3*x+3 := by omega
  have e4 : 3*x+3-1=3*x+2 := by omega
  have e5 : 3*x+3+1=3*x+4 := by omega
  have e6 : 3*x+3+1=3*x+4 := by omega
  simp only [hEdge,vEdge,ex,e1,e2,e3,e4,e5,add_zero] at ea eb da db na nb ⊢
  have hb:=R.hbit x 0
  simp only [hEdge] at hb
  have z0 : (3:Int)*0=0 := by decide
  have z1 : (3:Int)*(-1)+2 = -1 := by decide
  have z2 : (3:Int)*(-1)+3 = 0 := by decide
  have z3 : (0:Int)-1 = -1 := by decide
  have z4 : (0:Int)+1=1 := by decide
  have z5 : (0:Int)+2=2 := by decide
  simp only [z0,z1,z2,z3,z4,z5] at da db na nb ea eb hb ⊢
  omega

/-- The last east bit is fixed by the dimensions, not by the choice of cover. -/
theorem east_last (w h : Int) (A B : Int → Int → Nat) (r : Routing w h A B) :
    A (w-1) (h-1) = if h=w then 0 else 1 := by
  have hw:=r.width
  have hh:=r.height
  let i := (w-1).toNat
  have he : (i:Int)=w-1 := by dsimp [i]; omega
  rcases aspect w h A B r with eq|eq
  · have a:=(route_prefix w h A B r i (by omega) (by omega)).1
    unfold stateA at a
    have ha:=a.2.2.1
    rw [he] at ha
    simpa [eq] using ha
  · have b:=(route_prefix w h A B r i (by omega) (by omega)).2 (by omega)
    unfold stateB at b
    have hb:=b.2.2.1
    have e : (i:Int)+1=h-1 := by omega
    rw [e,he] at hb
    have neq : h≠w := by omega
    simpa [neq] using hb

/-- Actual fine-graph uniqueness: two independent tight covers with the
    normalized west stub have identical active edge bits in a full rectangle. -/
theorem full_independent_routing_unique
    (H D E : Finset Cell) (w h : Nat) (F : Frame H w h) (full : Full H w h)
    (hsD : D⊆block H) (hdD : dominatesMask H D) (hiD : independent D)
    (smallD : D.card≤2*H.card+1) (westD : (0,1)∈D)
    (hsE : E⊆block H) (hdE : dominatesMask H E) (hiE : independent E)
    (smallE : E.card≤2*H.card+1) (westE : (0,1)∈E)
    (n : Nat) (hn : n<h) :
    (∀ x : Int, -1≤x → x<(w:Int) → hEdge D x (n:Int)=hEdge E x (n:Int)) ∧
    (∀ x : Int, 0≤x → x<(w:Int) → vEdge D x (n:Int)=vEdge E x (n:Int)) := by
  have r:=routing_frame_west H D w h F hsD hdD smallD westD
  have s:=routing_frame_west H E w h F hsE hdE smallE westE
  have uD : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp => port_count_one H D hdD (frame_small_budget H D w h F hsD hdD smallD).2 p hp
  have uE : ∀ p∈maskPorts H, (hitNeighbors E p).card=1 :=
    fun p hp => port_count_one H E hdE (frame_small_budget H E w h F hsE hdE smallE).2 p hp
  apply routing_rows_unique _ _ _ _ _ _ r s
  · intro x y hx hx' hy hy'
    exact independent_face_even H D hsD uD hiD x y (full _ _ hx (by omega) hy (by omega))
      (full _ _ (by omega) hx' hy (by omega)) (full _ _ (by omega) hx' (by omega) hy')
      (full _ _ hx (by omega) (by omega) hy')
  · intro x y hx hx' hy hy'
    exact independent_face_even H E hsE uE hiE x y (full _ _ hx (by omega) hy (by omega))
      (full _ _ (by omega) hx' hy (by omega)) (full _ _ (by omega) hx' (by omega) hy')
      (full _ _ hx (by omega) (by omega) hy')
  · intro y hy hy'
    by_cases e : y=0
    · rw [e,r.westStart,s.westStart]
    · rw [r.westRest y (by omega) hy',s.westRest y (by omega) hy']
  · intro y hy hy'
    by_cases e : y=(h:Int)-1
    · rw [e,east_last _ _ _ _ r,east_last _ _ _ _ s]
    · rw [r.eastRest y hy (by omega),s.eastRest y hy (by omega)]
  · intro x hx hx'
    rw [top_row_zero H D w h F hsD hdD uD r x hx hx',
        top_row_zero H E w h F hsE hdE uE s x hx hx']
  · omega

#print axioms top_row_zero
#print axioms east_last
#print axioms full_independent_routing_unique

end PerforatedGridProofCounting

end
