module

public import Near

@[expose] public section

namespace PerforatedGridProofCountRigidity
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofFrontier PerforatedGridProofCounting PerforatedGridProofNear

def cornersEq (D E : Finset Cell) (x y : Int) : Prop :=
  sel D (3*x) (3*y)=sel E (3*x) (3*y) ∧
  sel D (3*x+2) (3*y)=sel E (3*x+2) (3*y) ∧
  sel D (3*x+2) (3*y+2)=sel E (3*x+2) (3*y+2) ∧
  sel D (3*x) (3*y+2)=sel E (3*x) (3*y+2)

theorem corners_from_nw (H D E : Finset Cell)
    (hsD : D⊆block H) (hsE : E⊆block H)
    (uD : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (uE : ∀ p∈maskPorts H, (hitNeighbors E p).card=1)
    (x y : Int) (hp : (x,y)∈H)
    (n : vEdge D x (y-1)=vEdge E x (y-1))
    (e : hEdge D x y=hEdge E x y)
    (s : vEdge D x y=vEdge E x y)
    (nw : sel D (3*x) (3*y)=sel E (3*x) (3*y)) :
    cornersEq D E x y := by
  have a:=four_port_equations H D hsD uD x y hp
  have b:=four_port_equations H E hsE uE x y hp
  unfold cornersEq
  omega

theorem nw_iff_ne (H D E : Finset Cell)
    (hsD : D⊆block H) (hsE : E⊆block H)
    (uD : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (uE : ∀ p∈maskPorts H, (hitNeighbors E p).card=1)
    (x y : Int) (hp : (x,y)∈H)
    (n : vEdge D x (y-1)=vEdge E x (y-1)) :
    (sel D (3*x) (3*y)=sel E (3*x) (3*y)) ↔
    (sel D (3*x+2) (3*y)=sel E (3*x+2) (3*y)) := by
  have a:=(four_port_equations H D hsD uD x y hp).1
  have b:=(four_port_equations H E hsE uE x y hp).1
  omega

theorem nw_iff_next (H D E : Finset Cell)
    (hsD : D⊆block H) (hsE : E⊆block H)
    (uD : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (uE : ∀ p∈maskPorts H, (hitNeighbors E p).card=1)
    (hiD : independent D) (hiE : independent E)
    (x y : Int) (hp : (x,y)∈H) (hq : (x+1,y)∈H)
    (n : vEdge D x (y-1)=vEdge E x (y-1))
    (e : hEdge D x y=hEdge E x y) :
    (sel D (3*x) (3*y)=sel E (3*x) (3*y)) ↔
    (sel D (3*(x+1)) (3*y)=sel E (3*(x+1)) (3*y)) := by
  have a:=(independent_horizontal_face H D hsD uD hiD x y hp hq).1
  have b:=(independent_horizontal_face H E hsE uE hiE x y hp hq).1
  have c:=nw_iff_ne H D E hsD hsE uD uE x y hp n
  have eq : 3*(x+1)=3*x+3 := by omega
  rw [eq]
  constructor
  · intro h
    have h':=c.mp h
    omega
  · intro h
    apply c.mpr
    omega

theorem row_chain (P : Int → Prop) (w : Nat)
    (step : ∀ x : Int, 0≤x → x+1<(w:Int) → (P x ↔ P (x+1)))
    (x : Nat) (hx : x<w) : P 0 ↔ P (x:Int) := by
  induction x with
  | zero => simp
  | succ i ih =>
    have p:=ih (by omega)
    have q:=step (i:Int) (by omega) (by omega)
    simpa using p.trans q

/-- All corner selection bits are fixed by the normalized boundary stub,
    independently of the choice of the two-port block along the staircase. -/
theorem full_corners_unique (H D E : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h)
    (hsD : D⊆block H) (hdD : dominatesMask H D) (hiD : independent D)
    (smallD : D.card≤2*H.card+1) (westD : (0,1)∈D)
    (hsE : E⊆block H) (hdE : dominatesMask H E) (hiE : independent E)
    (smallE : E.card≤2*H.card+1) (westE : (0,1)∈E)
    (y : Nat) (hy : y<h) (x : Nat) (hx : x<w) :
    cornersEq D E (x:Int) (y:Int) := by
  have r:=routing_frame_west H D w h F hsD hdD smallD westD
  have s:=routing_frame_west H E w h F hsE hdE smallE westE
  have uD : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp => port_count_one H D hdD (frame_small_budget H D w h F hsD hdD smallD).2 p hp
  have uE : ∀ p∈maskPorts H, (hitNeighbors E p).card=1 :=
    fun p hp => port_count_one H E hdE (frame_small_budget H E w h F hsE hdE smallE).2 p hp
  have row := full_independent_routing_unique H D E w h F full hsD hdD hiD smallD westD
    hsE hdE hiE smallE westE y hy
  have north : ∀ z : Int, 0≤z → z<(w:Int) → vEdge D z ((y:Int)-1)=vEdge E z ((y:Int)-1) := by
    intro z hz hz'
    by_cases zy : y=0
    · subst y
      change vEdge D z (-1)=vEdge E z (-1)
      rw [r.north z hz hz',s.north z hz hz']
    · have prev := (full_independent_routing_unique H D E w h F full hsD hdD hiD smallD westD
          hsE hdE hiE smallE westE (y-1) (by omega)).2 z hz hz'
      have e : ((y-1:Nat):Int)=(y:Int)-1 := by omega
      rw [e] at prev
      exact prev
  let P : Int → Prop := fun z => sel D (3*z) (3*(y:Int))=sel E (3*z) (3*(y:Int))
  have step : ∀ z : Int, 0≤z → z+1<(w:Int) → (P z ↔ P (z+1)) := by
    intro z hz hz'
    exact nw_iff_next H D E hsD hsE uD uE hiD hiE z (y:Int)
      (full z _ hz (by omega) (by omega) (by omega))
      (full (z+1) _ (by omega) hz' (by omega) (by omega))
      (north z hz (by omega)) (row.1 z (by omega) (by omega))
  have at0 : P 0 := by
    by_cases ysmall : y<w
    · have a:=(route_prefix _ _ _ _ r y (by omega) (by omega)).1
      have b:=(route_prefix _ _ _ _ s y (by omega) (by omega)).1
      have hp:=full (y:Int) (y:Int) (by omega) (by omega) (by omega) (by omega)
      have d:=(four_port_equations H D hsD uD _ _ hp).2.2.2
      have e:=(four_port_equations H E hsE uE _ _ hp).2.2.2
      have hd : P (y:Int) := by
        dsimp [P]
        have a1:=a.1
        have b1:=b.1
        omega
      exact (row_chain P w step y ysmall).mpr hd
    · have asp:=aspect _ _ _ _ r
      have hw:=F.wide
      have ey : y=w := by omega
      let i := w-1
      have ei : (i:Int)+1=(y:Int) := by dsimp [i]; omega
      have a:=(route_prefix _ _ _ _ r i (by dsimp [i]; omega) (by dsimp [i]; omega)).2 (by omega)
      have b:=(route_prefix _ _ _ _ s i (by dsimp [i]; omega) (by dsimp [i]; omega)).2 (by omega)
      have hp:=full (i:Int) (y:Int) (by omega) (by dsimp [i]; omega) (by omega) (by omega)
      have d:=(four_port_equations H D hsD uD _ _ hp).1
      have e:=(four_port_equations H E hsE uE _ _ hp).1
      have en : (y:Int)-1=(i:Int) := by omega
      rw [en] at d e
      have hd : P (i:Int) := by
        dsimp [P]
        have a1:=a.1
        have b1:=b.1
        omega
      exact (row_chain P w step i (by dsimp [i]; omega)).mpr hd
  exact corners_from_nw H D E hsD hsE uD uE (x:Int) (y:Int)
    (full _ _ (by omega) (by omega) (by omega) (by omega))
    (north _ (by omega) (by omega)) (row.1 _ (by omega) (by omega))
    (row.2 _ (by omega) (by omega)) ((row_chain P w step x hx).mp at0)

#print axioms full_corners_unique
/-- Binary nonincreasing sequence with a selected first bit has a unique
    threshold. This is the discrete mechanism behind the single two-port block. -/
theorem incoming_cut (I : Nat → Nat) (n : Nat)
    (bits : ∀ j≤n, I j≤1) (start : I 0=1)
    (mon : ∀ j<n, I (j+1)≤I j) :
    ∃ k≤n, ∀ j≤n, I j=(if j≤k then 1 else 0) := by
  induction n with
  | zero =>
    refine ⟨0,by omega,?_⟩
    intro j hj
    have e : j=0 := by omega
    simpa [e] using start
  | succ n ih =>
    obtain ⟨k,hk,hh⟩ := ih (fun j hj=>bits j (by omega)) (fun j hj=>mon j (by omega))
    by_cases one : I (n+1)=1
    · have prev:=mon n (by omega)
      have bound:=bits n (by omega)
      have hn : I n=1 := by omega
      have en:=hh n (by omega)
      have kn : k=n := by
        by_contra e
        have lt : ¬ n≤k := by omega
        simp [lt] at en
        omega
      refine ⟨n+1,by omega,?_⟩
      intro j hj
      by_cases last : j=n+1
      · simpa [last] using one
      · have h:=hh j (by omega)
        have jl : j≤n := by omega
        have jl' : j≤n+1 := by omega
        simpa [kn,jl,jl'] using h
    · have bound:=bits (n+1) (by omega)
      have zero : I (n+1)=0 := by omega
      refine ⟨k,by omega,?_⟩
      intro j hj
      by_cases last : j=n+1
      · have notle : ¬ n+1≤k := by omega
        simpa [last,notle] using zero
      · exact hh j (by omega)

/-- If each internal edge chooses exactly one endpoint, each path block
    chooses at least one port, and the two boundary stubs are selected,
    there is exactly one switching index. -/
theorem staircase_threshold (I O : Nat → Nat) (n : Nat)
    (ibits : ∀ j≤n, I j≤1) (obits : ∀ j≤n, O j≤1)
    (start : I 0=1) (finish : O n=1)
    (edges : ∀ j<n, O j+I (j+1)=1)
    (localCover : ∀ j≤n, 1≤I j+O j) :
    ∃ k≤n, (∀ j≤n, I j=(if j≤k then 1 else 0) ∧
      O j=(if k≤j then 1 else 0)) ∧
      (∀ j≤n, (I j=1 ∧ O j=1) ↔ j=k) := by
  have mon : ∀ j<n, I (j+1)≤I j := by
    intro j hj
    have e:=edges j hj
    have l:=localCover j (by omega)
    omega
  obtain ⟨k,hk,hI⟩:=incoming_cut I n ibits start mon
  have hO : ∀ j≤n, O j=(if k≤j then 1 else 0) := by
    intro j hj
    by_cases last : j=n
    · subst j
      simpa [hk] using finish
    · have e:=edges j (by omega)
      have b:=hI (j+1) (by omega)
      by_cases h : k≤j
      · have h' : ¬ j+1≤k := by omega
        simp [h,h'] at b ⊢
        omega
      · have h' : j+1≤k := by omega
        simp [h,h'] at b ⊢
        omega
  refine ⟨k,hk,fun j hj=>⟨hI j hj,hO j hj⟩,?_⟩
  intro j hj
  rw [hI j hj,hO j hj]
  by_cases a : j≤k <;> by_cases b : k≤j <;> simp [a,b] <;> omega

/-- The support restrictions cut out a single interval of feasible thresholds;
    no enumeration of all bit vectors is needed. -/
theorem support_interval (before after : Nat → Prop) (k n : Nat) (hk : k≤n) :
    (∀ j≤n, (before j → (if j≤k then 1 else 0 : Nat)=1) ∧
              (after j → (if k≤j then 1 else 0 : Nat)=1)) ↔
    (∀ j≤n, (before j → j≤k) ∧ (after j → k≤j)) := by
  constructor <;> intro h j hj
  · have e:=h j hj
    constructor
    · intro hb
      have f:=e.1 hb
      by_contra hn
      simp [hn] at f
    · intro hb
      have f:=e.2 hb
      by_contra hn
      simp [hn] at f
  · have e:=h j hj
    exact ⟨fun hb=>by simp [e.1 hb],fun hb=>by simp [e.2 hb]⟩

#print axioms staircase_threshold
#print axioms support_interval

/-- Active faces exclude both of their own incident corner selections,
    even at an absent block (where every fine cell is absent). -/
theorem active_corners_zero (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (x y : Int) :
    (hEdge D (x-1) y=1 → sel D (3*x) (3*y)=0 ∧ sel D (3*x) (3*y+2)=0) ∧
    (hEdge D x y=1 → sel D (3*x+2) (3*y)=0 ∧ sel D (3*x+2) (3*y+2)=0) ∧
    (vEdge D x (y-1)=1 → sel D (3*x) (3*y)=0 ∧ sel D (3*x+2) (3*y)=0) ∧
    (vEdge D x y=1 → sel D (3*x) (3*y+2)=0 ∧ sel D (3*x+2) (3*y+2)=0) := by
  by_cases hp : (x,y)∈H
  · have e:=four_port_equations H D hs hu x y hp
    omega
  · have z : ∀ a b : Int, 0≤a → a<3 → 0≤b → b<3 → sel D (3*x+a) (3*y+b)=0 := by
      intro a b ha ha' hb hb'
      apply sel_zero
      intro hm
      exact absent_block_cell H x y a b hp ⟨ha,ha'⟩ ⟨hb,hb'⟩ (hs hm)
    have a:=z 0 0 (by decide) (by decide) (by decide) (by decide)
    have b:=z 2 0 (by decide) (by decide) (by decide) (by decide)
    have c:=z 2 2 (by decide) (by decide) (by decide) (by decide)
    have d:=z 0 2 (by decide) (by decide) (by decide) (by decide)
    simp only [add_zero] at a b c d
    omega

theorem local_A_ports (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (i : Int) (hp : (i,i)∈H)
    (r : stateA (hEdge D) (vEdge D) i) :
    1≤sel D (3*i) (3*i+1)+sel D (3*i+1) (3*i+2) := by
  have a:=active_corners_zero H D hs hu i i
  have b:=active_corners_zero H D hs hu (i-1) i
  have c:=active_corners_zero H D hs hu i (i+1)
  have z:= (a.1 r.1).2
  have zb:=(b.2.1 r.1).2
  have e : i+1-1=i := by omega
  rw [e] at c
  have zc:=(c.2.2.1 r.2.2.2).1
  have dom:=fine_dom_count H D hd _ _ (coarse_corner H i i hp 0 2 (by decide) (by decide))
  have x1 : 3*i+0=3*i := by omega
  have x2 : 3*(i-1)+2=3*i-1 := by omega
  have x3 : 3*(i+1)=3*i+3 := by omega
  have x4 : 3*i+2-1=3*i+1 := by omega
  have x5 : 3*i+2+1=3*i+3 := by omega
  simp only [x1,x2,x3,x4,x5] at dom zb zc
  omega

theorem local_B_ports (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (i : Int) (hp : (i,i+1)∈H)
    (r : stateB (hEdge D) (vEdge D) i) :
    1≤sel D (3*i+1) (3*(i+1))+sel D (3*i+2) (3*(i+1)+1) := by
  have a:=active_corners_zero H D hs hu i (i+1)
  have b:=active_corners_zero H D hs hu i i
  have c:=active_corners_zero H D hs hu (i+1) (i+1)
  have e : i+1-1=i := by omega
  rw [e] at a c
  have z:=(a.2.1 r.2.2.1).1
  have zb:=(b.2.2.2 r.1).2
  have zc:=(c.1 r.2.2.1).1
  have dom:=fine_dom_count H D hd _ _ (coarse_corner H i (i+1) hp 2 0 (by decide) (by decide))
  have x1 : 3*(i+1)+0=3*(i+1) := by omega
  have x2 : 3*(i+1)=3*i+3 := by omega
  have x3 : 3*i+2-1=3*i+1 := by omega
  have x4 : 3*i+2+1=3*i+3 := by omega
  have x5 : 3*i+3-1=3*i+2 := by omega
  have x6 : 3*i+3+1=3*i+4 := by omega
  simp only [add_zero,x2,x3,x4,x5,x6] at z zb zc dom ⊢
  omega

noncomputable def incoming (D : Finset Cell) (j : Nat) : Nat :=
  let i : Int := (j/2:Nat)
  if j%2=0 then sel D (3*i) (3*i+1) else sel D (3*i+1) (3*(i+1))
noncomputable def outgoing (D : Finset Cell) (j : Nat) : Nat :=
  let i : Int := (j/2:Nat)
  if j%2=0 then sel D (3*i+1) (3*i+2) else sel D (3*i+2) (3*(i+1)+1)

theorem path_ports_threshold (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D) :
    ∃ k≤w+h-2, (∀ j≤w+h-2, incoming D j=(if j≤k then 1 else 0) ∧
      outgoing D j=(if k≤j then 1 else 0)) ∧
      (∀ j≤w+h-2, (incoming D j=1 ∧ outgoing D j=1) ↔ j=k) := by
  have R:=routing_frame_west H D w h F hs hd small west
  have asp:=aspect _ _ _ _ R
  have hw:=F.wide
  have hh:=F.tall
  have hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp=>port_count_one H D hd (frame_small_budget H D w h F hs hd small).2 p hp
  apply staircase_threshold
  · intro j hj
    unfold incoming
    split <;> apply sel_le_one
  · intro j hj
    unfold outgoing
    split <;> apply sel_le_one
  · change sel D 0 1=1
    exact sel_of_mem _ _ _ west
  · let n:=w+h-2
    let i:=w-1
    have hi : i<w := by dsimp [i]; omega
    have hi' : i<h := by dsimp [i]; omega
    have r := route_prefix _ _ _ _ R i (by omega) (by omega)
    have outside : ∀ x y : Int, (3*(w:Int)≤x ∨ 3*(h:Int)≤y) → sel D x y=0 := by
      intro x y he
      apply sel_zero
      intro hm
      have b:=frame_bounds H w h F _ _ (hs hm)
      omega
    rcases asp with e|e
    · have j0 : n%2=0 := by dsimp [n]; omega
      have j1 : n/2=i := by dsimp [n,i]; omega
      change outgoing D n=1
      simp only [outgoing,j0,j1,if_true]
      have v:=r.1.2.2.2
      unfold vEdge at v
      have z:=outside (3*(i:Int)+1) (3*(i:Int)+3) (by dsimp [i]; omega)
      omega
    · have j0 : n%2≠0 := by dsimp [n]; omega
      have j1 : n/2=i := by dsimp [n,i]; omega
      change outgoing D n=1
      simp only [outgoing,j0,j1,if_false]
      have b:=r.2 (by dsimp [i]; omega)
      have v:=b.2.2.1
      unfold hEdge at v
      have z:=outside (3*(i:Int)+3) (3*((i:Int)+1)+1) (by dsimp [i]; omega)
      omega
  · intro j hj
    let i:=j/2
    have hi : i<w := by dsimp [i]; omega
    have hi' : i<h := by dsimp [i]; omega
    have r:=route_prefix _ _ _ _ R i (by omega) (by omega)
    by_cases even : j%2=0
    · have eo : (j+1)%2≠0 := by omega
      have ei : (j+1)/2=i := by dsimp [i]; omega
      change outgoing D j+incoming D (j+1)=1
      simp only [outgoing,incoming,even,eo,if_true,if_false,ei]
      have v:=r.1.2.2.2
      unfold vEdge at v
      have e : 3*((i:Int)+1)=3*(i:Int)+3 := by omega
      rw [e]
      exact v
    · have eo : (j+1)%2=0 := by omega
      have ei : (j+1)/2=i+1 := by dsimp [i]; omega
      have b:=r.2 (by dsimp [i]; omega)
      simp only [outgoing,incoming,even,eo,if_true,if_false,ei]
      have v:=b.2.2.1
      unfold hEdge at v
      have e : 3*((i+1:Nat):Int)=3*(i:Int)+3 := by omega
      rw [e]
      exact v
  · intro j hj
    let i:=j/2
    have hi : i<w := by dsimp [i]; omega
    have hi' : i<h := by dsimp [i]; omega
    have r:=route_prefix _ _ _ _ R i (by omega) (by omega)
    by_cases even : j%2=0
    · simp only [incoming,outgoing,even,if_true]
      exact local_A_ports H D hs hd hu (i:Int) (full _ _ (by omega) (by omega) (by omega) (by omega)) r.1
    · simp only [incoming,outgoing,even,if_false]
      exact local_B_ports H D hs hd hu (i:Int)
        (full _ _ (by omega) (by omega) (by omega) (by dsimp [i]; omega)) (r.2 (by dsimp [i]; omega))

#print axioms path_ports_threshold

end PerforatedGridProofCountRigidity

end
