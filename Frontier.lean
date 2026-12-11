module

public import Generalization

@[expose] public section

namespace PerforatedGridProofFrontier
open PerforatedGridProofGeometry PerforatedGridProofGeneral

/-- Tight coverage at a coarse 2x2 intersection: each internal port pair
    has at most one selected endpoint. An active edge excludes its incident
    corner selections. If no corner is chosen all four require a local port.
    This finite lemma is independent of independence of the dominating set. -/
theorem no_three_local
    (a b c d p q r s t u v z : Nat)
    (edgeCap : p+q≤1 ∧ r+s≤1 ∧ t+u≤1 ∧ v+z≤1)
    (exclude : a+p+q≤1 ∧ b+p+q≤1 ∧ b+r+s≤1 ∧ c+r+s≤1 ∧
      c+t+u≤1 ∧ d+t+u≤1 ∧ d+v+z≤1 ∧ a+v+z≤1)
    (dom : 1≤a+b+d+p+z ∧ 1≤b+a+c+q+r ∧
      1≤c+b+d+s+t ∧ 1≤d+c+a+u+v) :
    p+q+r+s+t+u+v+z ≠ 3 := by
  intro he
  have ha : a=0 := by omega
  have hb : b=0 := by omega
  have hc : c=0 := by omega
  have hd : d=0 := by omega
  omega

/-- Abstract coarse edge model, including boundary stubs. Top-left starts
    at its west stub. The other active stub, if present, is at bottom-right.
    No independence assumption appears in this routing theorem. -/
structure Routing (w h : Int) (H V : Int → Int → Nat) : Prop where
  width : 3≤w
  height : 3≤h
  hbit : ∀ x y, H x y ≤ 1
  vbit : ∀ x y, V x y ≤ 1
  balance : ∀ x y, 0≤x → x<w → 0≤y → y<h →
    H (x-1) y + H x y = V x (y-1) + V x y
  noThree : ∀ x y, 0≤x → x+1<w → 0≤y → y+1<h →
    H x y + H x (y+1) + V x y + V (x+1) y ≠ 3
  westStart : H (-1) 0=1
  westRest : ∀ y, 0<y → y<h → H (-1) y=0
  north : ∀ x, 0≤x → x<w → V x (-1)=0
  eastRest : ∀ y, 0≤y → y<h-1 → H (w-1) y=0
  southRest : ∀ x, 0≤x → x<w-1 → V x (h-1)=0

def stateA (H V : Int → Int → Nat) (i : Int) : Prop :=
  H (i-1) i=1 ∧ V i (i-1)=0 ∧ H i i=0 ∧ V i i=1
def stateB (H V : Int → Int → Nat) (i : Int) : Prop :=
  V i i=1 ∧ H (i-1) (i+1)=0 ∧ H i (i+1)=1 ∧ V i (i+1)=0

theorem A_from_in (w h : Int) (H V : Int → Int → Nat) (R : Routing w h H V)
    (i : Int) (hi : 0≤i) (hw : i<w) (hh : i<h)
    (west : H (i-1) i=1) (north : V i (i-1)=0) :
    stateA H V i := by
  have b := R.balance i i hi hw hi hh
  have hv := R.vbit i i
  have he := R.hbit i i
  exact ⟨west,north,by omega,by omega⟩

theorem B_from_in (w h : Int) (H V : Int → Int → Nat) (R : Routing w h H V)
    (i : Int) (hi : 0≤i) (hw : i<w) (hh : i+1<h)
    (north : V i i=1) (west : H (i-1) (i+1)=0) :
    stateB H V i := by
  have b := R.balance i (i+1) hi hw (by omega) hh
  have heq : i+1-1=i := by omega
  rw [heq] at b
  have hv := R.vbit i (i+1)
  have he := R.hbit i (i+1)
  exact ⟨north,west,by omega,by omega⟩

theorem route_prefix (w h : Int) (H V : Int → Int → Nat) (R : Routing w h H V)
    (i : Nat) (hw : (i:Int)<w) (hh : (i:Int)<h) :
    stateA H V (i:Int) ∧ ((i:Int)+1<h → stateB H V (i:Int)) := by
  induction i with
  | zero =>
    have a : stateA H V 0 := A_from_in w h H V R 0 (by omega)
      (by have hw:=R.width; omega) (by have hh:=R.height; omega)
      (by simpa using R.westStart) (by simpa using R.north 0 (by omega) (by have hw:=R.width; omega))
    constructor
    · simpa using a
    · intro hb
      have b := B_from_in w h H V R 0 (by omega) (by omega) (by omega)
        a.2.2.2 (by simpa using R.westRest 1 (by omega) (by omega))
      simpa using b
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega) (by omega)
    have b := b (by omega)
    have square := R.noThree (i:Int) (i:Int) (by omega) (by omega) (by omega) (by omega)
    have north : V ((i:Int)+1) (i:Int)=0 := by
      have hv := R.vbit ((i:Int)+1) (i:Int)
      unfold stateA at a
      unfold stateB at b
      omega
    have ap : stateA H V ((i:Int)+1) := A_from_in w h H V R ((i:Int)+1)
      (by omega) (by omega) (by omega)
      (by have hb:=b.2.2.1; rw [Int.add_sub_cancel]; exact hb)
      (by rw [Int.add_sub_cancel]; exact north)
    constructor
    · simpa using ap
    · intro hb
      have square' := R.noThree (i:Int) ((i:Int)+1) (by omega) (by omega) (by omega) (by omega)
      have west : H (i:Int) ((i:Int)+1+1)=0 := by
        have he := R.hbit (i:Int) ((i:Int)+1+1)
        unfold stateA at ap
        unfold stateB at b
        omega
      have bp := B_from_in w h H V R ((i:Int)+1) (by omega) (by omega) (by omega)
        ap.2.2.2 (by rw [Int.add_sub_cancel]; exact west)
      simpa using bp

theorem aspect (w h : Int) (H V : Int → Int → Nat) (R : Routing w h H V) :
    h=w ∨ h=w+1 := by
  have hw:=R.width
  have hh:=R.height
  by_contra hn
  have cases : h<w ∨ w+1<h := by omega
  rcases cases with hs|hs
  · let i := (h-1).toNat
    have hi : (i:Int)=h-1 := by dsimp [i]; omega
    have a := (route_prefix w h H V R i (by omega) (by omega)).1
    have he := R.southRest (i:Int) (by omega) (by omega)
    rw [←hi] at he
    unfold stateA at a
    exact (by omega : False)
  · let i := (w-1).toNat
    have hi : (i:Int)=w-1 := by dsimp [i]; omega
    have b := (route_prefix w h H V R i (by omega) (by omega)).2 (by omega)
    have he := R.eastRest ((i:Int)+1) (by omega) (by omega)
    rw [←hi] at he
    unfold stateB at b
    exact (by omega : False)

noncomputable def sel (D : Finset Cell) (x y : Int) : Nat :=
  if (x,y)∈D then 1 else 0

theorem sel_le_one (D : Finset Cell) (x y : Int) : sel D x y≤1 := by
  unfold sel
  split <;> omega

theorem sel_zero (D : Finset Cell) (x y : Int) (hn : (x,y)∉D) :
    sel D x y=0 := by simp [sel,hn]

theorem sel_of_mem (D : Finset Cell) (x y : Int) (hm : (x,y)∈D) :
    sel D x y=1 := by simp [sel,hm]

theorem closed_count (D : Finset Cell) (x y : Int) :
    (hitNeighbors D (x,y)).card =
    sel D x y+sel D (x-1) y+sel D (x+1) y+sel D x (y-1)+sel D x (y+1) := by
  classical
  have e : hitNeighbors D (x,y)=({(x,y),(x-1,y),(x+1,y),(x,y-1),(x,y+1)}:Finset Cell).filter (fun q=>q∈D) := by
    ext q
    rcases q with ⟨u,v⟩
    rw [hitNeighbors_mem,Finset.mem_filter]
    simp [hit,adjacent,Prod.mk.injEq]
    constructor
    · rintro ⟨hd,hh⟩
      exact ⟨by omega,hd⟩
    · rintro ⟨hh,hd⟩
      exact ⟨hd,by omega⟩
  rw [e,card_filter_indicator]
  have h0 : (x,y)∉({(x-1,y),(x+1,y),(x,y-1),(x,y+1)}:Finset Cell) := by
    simp [Prod.mk.injEq] <;> omega
  have h1 : (x-1,y)∉({(x+1,y),(x,y-1),(x,y+1)}:Finset Cell) := by
    simp [Prod.mk.injEq] <;> omega
  have h2 : (x+1,y)∉({(x,y-1),(x,y+1)}:Finset Cell) := by
    simp [Prod.mk.injEq] <;> omega
  have h3 : (x,y-1)∉({(x,y+1)}:Finset Cell) := by
    simp [Prod.mk.injEq] <;> omega
  rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,
    Finset.sum_insert h3,Finset.sum_singleton]
  unfold sel
  omega

noncomputable def hEdge (D : Finset Cell) (x y : Int) : Nat :=
  sel D (3*x+2) (3*y+1)+sel D (3*x+3) (3*y+1)
noncomputable def vEdge (D : Finset Cell) (x y : Int) : Nat :=
  sel D (3*x+1) (3*y+2)+sel D (3*x+1) (3*y+3)

theorem center_zero (H D : Finset Cell) (hs : D⊆block H) (x y : Int) :
    sel D (3*x+1) (3*y+1)=0 := by
  apply sel_zero
  intro hm
  have hv := (block_mem H _ _).mp (hs hm)
  exact hv.2 ⟨by omega,by omega⟩

theorem port_count_one (H D : Finset Cell) (hd : dominatesMask H D) (hE : maskSurplus H D=0)
    (p : Cell) (hp : p∈maskPorts H) : (hitNeighbors D p).card=1 := by
  have h1 := mask_hit_pos H D hd p hp
  have h2 : (hitNeighbors D p).card-1≤maskSurplus H D := by
    unfold maskSurplus
    exact Finset.single_le_sum (f := fun p => (hitNeighbors D p).card-1) (fun b _ => Nat.zero_le _) hp
  omega

theorem coarse_port (H : Finset Cell) (x y : Int) (hp : (x,y)∈H) (a b : Int)
    (ha : 0≤a ∧ a<3) (hb : 0≤b ∧ b<3) (hr : portResid a b) :
    (3*x+a,3*y+b)∈maskPorts H := by
  apply (maskPorts_mem _ _ _).mpr
  have ex : (3*x+a)/3=x := by omega
  have ey : (3*y+b)/3=y := by omega
  refine ⟨by simpa only [ex,ey] using hp,?_⟩
  unfold portResid at hr ⊢
  omega

theorem four_port_equations (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (x y : Int) (hp : (x,y)∈H) :
    sel D (3*x) (3*y)+sel D (3*x+2) (3*y)+vEdge D x (y-1)=1 ∧
    sel D (3*x+2) (3*y)+sel D (3*x+2) (3*y+2)+hEdge D x y=1 ∧
    sel D (3*x+2) (3*y+2)+sel D (3*x) (3*y+2)+vEdge D x y=1 ∧
    sel D (3*x) (3*y+2)+sel D (3*x) (3*y)+hEdge D (x-1) y=1 := by
  have hn := hu _ (coarse_port H x y hp 1 0 (by decide) (by decide) (by simp [portResid]))
  have he := hu _ (coarse_port H x y hp 2 1 (by decide) (by decide) (by simp [portResid]))
  have hss := hu _ (coarse_port H x y hp 1 2 (by decide) (by decide) (by simp [portResid]))
  have hw := hu _ (coarse_port H x y hp 0 1 (by decide) (by decide) (by simp [portResid]))
  simp only [add_zero] at hn hw
  rw [closed_count] at hn he hss hw
  have x1 : 3*x+1-1=3*x := by omega
  have x2 : 3*x+1+1=3*x+2 := by omega
  have x3 : 3*x+2-1=3*x+1 := by omega
  have x4 : 3*x+2+1=3*x+3 := by omega
  have x5 : 3*(x-1)+2=3*x-1 := by omega
  have x6 : 3*(x-1)+3=3*x := by omega
  have y1 : 3*y+1-1=3*y := by omega
  have y2 : 3*y+1+1=3*y+2 := by omega
  have y3 : 3*y+2-1=3*y+1 := by omega
  have y4 : 3*y+2+1=3*y+3 := by omega
  have y5 : 3*(y-1)+2=3*y-1 := by omega
  have y6 : 3*(y-1)+3=3*y := by omega
  simp only [x1,x2,x3,x4,y1,y2,y3,y4,center_zero H D hs x y] at hn he hss hw
  simp only [vEdge,hEdge,x5,x6,y5,y6]
  omega

theorem exact_block_balance (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (x y : Int) (hp : (x,y)∈H) :
    hEdge D (x-1) y+hEdge D x y=vEdge D x (y-1)+vEdge D x y := by
  have he := four_port_equations H D hs hu x y hp
  omega

theorem hEdge_bit (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (x y : Int) :
    hEdge D x y≤1 := by
  by_cases hm : (3*x+2,3*y+1)∈D
  · have hp := (block_mem H _ _).mp (hs hm)
    have ex : (3*x+2)/3=x := by omega
    have ey : (3*y+1)/3=y := by omega
    rw [ex,ey] at hp
    have he := four_port_equations H D hs hu x y hp.1
    omega
  · have hz := sel_zero D _ _ hm
    have hb := sel_le_one D (3*x+3) (3*y+1)
    unfold hEdge
    omega

theorem vEdge_bit (H D : Finset Cell) (hs : D⊆block H)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1) (x y : Int) :
    vEdge D x y≤1 := by
  by_cases hm : (3*x+1,3*y+2)∈D
  · have hp := (block_mem H _ _).mp (hs hm)
    have ex : (3*x+1)/3=x := by omega
    have ey : (3*y+2)/3=y := by omega
    rw [ex,ey] at hp
    have he := four_port_equations H D hs hu x y hp.1
    omega
  · have hz := sel_zero D _ _ hm
    have hb := sel_le_one D (3*x+1) (3*y+3)
    unfold vEdge
    omega

theorem coarse_corner (H : Finset Cell) (x y : Int) (hp : (x,y)∈H)
    (a b : Int) (ha : a=0 ∨ a=2) (hb : b=0 ∨ b=2) :
    (3*x+a,3*y+b)∈block H := by
  apply (block_mem H _ _).mpr
  have ex : (3*x+a)/3=x := by omega
  have ey : (3*y+b)/3=y := by omega
  exact ⟨by simpa only [ex,ey] using hp,by omega⟩

theorem fine_dom_count (H D : Finset Cell) (hd : dominatesMask H D)
    (x y : Int) (hp : (x,y)∈block H) :
    1≤sel D x y+sel D (x-1) y+sel D (x+1) y+sel D x (y-1)+sel D x (y+1) := by
  obtain ⟨q,hq,hh⟩ := hd _ hp
  have hm : q∈hitNeighbors D (x,y) := (hitNeighbors_mem _ _ _).mpr ⟨hq,hh⟩
  have hpos := Finset.card_pos.mpr ⟨q,hm⟩
  rw [closed_count] at hpos
  omega

/-- No 3 active sides at any complete coarse square, proved from the actual
    fine graph, not assumed as an extra routing axiom. -/
theorem exact_no_three (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D)
    (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (x y : Int) (ha : (x,y)∈H) (hb : (x+1,y)∈H)
    (hc : (x+1,y+1)∈H) (he : (x,y+1)∈H) :
    hEdge D x y+hEdge D x (y+1)+vEdge D x y+vEdge D (x+1) y≠3 := by
  have ea := four_port_equations H D hs hu x y ha
  have eb := four_port_equations H D hs hu (x+1) y hb
  have ec := four_port_equations H D hs hu (x+1) (y+1) hc
  have ed := four_port_equations H D hs hu x (y+1) he
  have da := fine_dom_count H D hd _ _ (coarse_corner H x y ha 2 2 (by decide) (by decide))
  have db := fine_dom_count H D hd _ _ (coarse_corner H (x+1) y hb 0 2 (by decide) (by decide))
  have dc := fine_dom_count H D hd _ _ (coarse_corner H (x+1) (y+1) hc 0 0 (by decide) (by decide))
  have dd := fine_dom_count H D hd _ _ (coarse_corner H x (y+1) he 2 0 (by decide) (by decide))
  have x1 : 3*(x+1)=3*x+3 := by omega
  have y1 : 3*(y+1)=3*y+3 := by omega
  have x2 : x+1-1=x := by omega
  have y2 : y+1-1=y := by omega
  have x3 : 3*x+2-1=3*x+1 := by omega
  have y3 : 3*y+2-1=3*y+1 := by omega
  have x4 : 3*x+2+1=3*x+3 := by omega
  have y4 : 3*y+2+1=3*y+3 := by omega
  have x5 : 3*x+3-1=3*x+2 := by omega
  have y5 : 3*y+3-1=3*y+2 := by omega
  have x6 : 3*x+3+1=3*x+4 := by omega
  have y6 : 3*y+3+1=3*y+4 := by omega
  have x7 : 3*x+3+1=3*(x+1)+1 := by omega
  have y7 : 3*y+3+1=3*(y+1)+1 := by omega
  simp only [x2,y2,x1,y1,add_zero] at ea eb ec ed
  simp only [x1,y1,add_zero,x3,y3,x4,y4,x5,y5,x6,y6] at da db dc dd
  have a1 : hEdge D x y≤1 := hEdge_bit H D hs hu x y
  have a2 : hEdge D x (y+1)≤1 := hEdge_bit H D hs hu x (y+1)
  have a3 : vEdge D x y≤1 := vEdge_bit H D hs hu x y
  have a4 : vEdge D (x+1) y≤1 := vEdge_bit H D hs hu (x+1) y
  have x8 : 3*x+3+1=3*x+4 := by omega
  have y8 : 3*y+3+1=3*y+4 := by omega
  simp only [hEdge,vEdge,x1,y1,x8,y8] at ea eb ec ed a1 a2 a3 a4 ⊢
  intro bad
  -- All four intersection corners must vanish because at least one incident
  -- face is active. The four domination inequalities then require four ports.
  have za : sel D (3*x+2) (3*y+2)=0 := by omega
  have zb : sel D (3*x+3) (3*y+2)=0 := by omega
  have zc : sel D (3*x+3) (3*y+3)=0 := by omega
  have zd : sel D (3*x+2) (3*y+3)=0 := by omega
  omega

/-- A missing opposite block makes a selected port a unit defect. -/
theorem absent_block_cell (H : Finset Cell) (x y a b : Int)
    (hole : (x,y)∉H) (ha : 0≤a ∧ a<3) (hb : 0≤b ∧ b<3) :
    (3*x+a,3*y+b)∉block H := by
  intro hp
  have h := (block_mem H _ _).mp hp
  have ex : (3*x+a)/3=x := by omega
  have ey : (3*y+b)/3=y := by omega
  exact hole (by simpa only [ex,ey] using h.1)

theorem unmatched_port_degree (H : Finset Cell) (x y dx dy : Int)
    (hp : (x,y)∈block H)
    (dir : (dx=1 ∧ dy=0 ∧ x%3=2 ∧ y%3=1) ∨
      (dx= -1 ∧ dy=0 ∧ x%3=0 ∧ y%3=1) ∨
      (dx=0 ∧ dy=1 ∧ x%3=1 ∧ y%3=2) ∨
      (dx=0 ∧ dy= -1 ∧ x%3=1 ∧ y%3=0))
    (absent : (x+dx,y+dy)∉block H) : (maskPortNeighbors H (x,y)).card=1 := by
  classical
  have hv := (block_mem H _ _).mp hp
  have hr : portResid x y := by unfold portResid; omega
  have hport : (x,y)∈maskPorts H := (maskPorts_mem H _ _).mpr ⟨hv.1,hr⟩
  have e : maskPortNeighbors H (x,y)={(x,y)} := by
    ext p
    rcases p with ⟨u,v⟩
    constructor
    · intro hm
      have hh:=Finset.mem_filter.mp hm
      have hres:=((maskPorts_mem H _ _).mp hh.1).2
      have hhit:=hh.2
      unfold portResid at hres
      simp [hit,adjacent,Prod.mk.injEq] at hhit
      have hc : (u=x ∧ v=y) ∨ (u=x+dx ∧ v=y+dy) := by omega
      rcases hc with ⟨rfl,rfl⟩|⟨hu,hv'⟩
      · simp
      · exact False.elim (absent (by rw [←hu,←hv']; exact maskPorts_subset H hh.1))
    · intro hm
      have he:=Finset.mem_singleton.mp hm
      rw [he]
      exact Finset.mem_filter.mpr ⟨hport,Or.inl rfl⟩
  rw [e]
  simp

def NoInnerDefect (H D : Finset Cell) (w h : Nat) : Prop :=
  ∀ x y : Int, (x,y)∈D → (maskPortNeighbors H (x,y)).card=1 →
    x=0 ∨ x=3*(w:Int)-1 ∨ y=0 ∨ y=3*(h:Int)-1

theorem hEdge_missing_zero (H D : Finset Cell) (w h : Nat) (hs : D⊆block H)
    (ban : NoInnerDefect H D w h) (x y : Int)
    (hx : 0≤x) (hx' : x+1<(w:Int)) (hy : 0≤y) (hy' : y<(h:Int))
    (hole : (x,y)∉H ∨ (x+1,y)∉H) : hEdge D x y=0 := by
  rcases hole with hole|hole
  · have missing := absent_block_cell H x y 2 1 hole (by decide) (by decide)
    have m1 : (3*x+2,3*y+1)∉D := fun hp=>missing (hs hp)
    have m2 : (3*x+3,3*y+1)∉D := by
      intro hp
      have deg:=unmatched_port_degree H (3*x+3) (3*y+1) (-1) 0 (hs hp)
        (by omega) (by
          have e : 3*x+3+(-1)=3*x+2 := by omega
          simpa only [e,add_zero] using missing)
      have ho:=ban _ _ hp deg
      omega
    simp [hEdge,sel,m1,m2]
  · have missing : (3*x+3,3*y+1)∉block H := by
      have hm:=absent_block_cell H (x+1) y 0 1 hole (by decide) (by decide)
      have e : 3*(x+1)+0=3*x+3 := by omega
      simpa only [e] using hm
    have m2 : (3*x+3,3*y+1)∉D := fun hp=>missing (hs hp)
    have m1 : (3*x+2,3*y+1)∉D := by
      intro hp
      have deg:=unmatched_port_degree H (3*x+2) (3*y+1) 1 0 (hs hp)
        (by omega) (by
          have e : 3*x+2+1=3*x+3 := by omega
          simpa only [e,add_zero] using missing)
      have ho:=ban _ _ hp deg
      omega
    simp [hEdge,sel,m1,m2]

theorem vEdge_missing_zero (H D : Finset Cell) (w h : Nat) (hs : D⊆block H)
    (ban : NoInnerDefect H D w h) (x y : Int)
    (hx : 0≤x) (hx' : x<(w:Int)) (hy : 0≤y) (hy' : y+1<(h:Int))
    (hole : (x,y)∉H ∨ (x,y+1)∉H) : vEdge D x y=0 := by
  rcases hole with hole|hole
  · have missing:=absent_block_cell H x y 1 2 hole (by decide) (by decide)
    have m1 : (3*x+1,3*y+2)∉D := fun hp=>missing (hs hp)
    have m2 : (3*x+1,3*y+3)∉D := by
      intro hp
      have deg:=unmatched_port_degree H (3*x+1) (3*y+3) 0 (-1) (hs hp)
        (by omega) (by
          have e : 3*y+3+(-1)=3*y+2 := by omega
          simpa only [e,add_zero] using missing)
      have ho:=ban _ _ hp deg
      omega
    simp [vEdge,sel,m1,m2]
  · have missing : (3*x+1,3*y+3)∉block H := by
      have hm:=absent_block_cell H x (y+1) 1 0 hole (by decide) (by decide)
      have e : 3*(y+1)+0=3*y+3 := by omega
      simpa only [e] using hm
    have m2 : (3*x+1,3*y+3)∉D := fun hp=>missing (hs hp)
    have m1 : (3*x+1,3*y+2)∉D := by
      intro hp
      have deg:=unmatched_port_degree H (3*x+1) (3*y+2) 0 1 (hs hp)
        (by omega) (by
          have e : 3*y+2+1=3*y+3 := by omega
          simpa only [e,add_zero] using missing)
      have ho:=ban _ _ hp deg
      omega
    simp [vEdge,sel,m1,m2]

/-- Extend the routing equations across holes by setting every incident
    internal edge to zero. This does not assert the absent block is a graph vertex. -/
theorem balance_over_frame (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (ban : NoInnerDefect H D w h) (x y : Int)
    (hx : 0≤x) (hx' : x<(w:Int)) (hy : 0≤y) (hy' : y<(h:Int)) :
    hEdge D (x-1) y+hEdge D x y=vEdge D x (y-1)+vEdge D x y := by
  by_cases hp : (x,y)∈H
  · exact exact_block_balance H D hs hu _ _ hp
  · have nb : ¬(x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) :=
      fun hb=>hp (F.border _ _ hx hx' hy hy' hb)
    have el:=hEdge_missing_zero H D w h hs ban (x-1) y (by omega) (by omega) hy hy'
      (Or.inr (by
        have e : x-1+1=x := by omega
        simpa only [e] using hp))
    have er:=hEdge_missing_zero H D w h hs ban x y hx (by omega) hy hy' (Or.inl hp)
    have et:=vEdge_missing_zero H D w h hs ban x (y-1) hx hx' (by omega) (by omega)
      (Or.inr (by
        have e : y-1+1=y := by omega
        simpa only [e] using hp))
    have eb:=vEdge_missing_zero H D w h hs ban x y hx hx' hy (by omega) (Or.inl hp)
    omega

theorem no_three_over_frame (H D : Finset Cell) (w h : Nat) (hs : D⊆block H)
    (hd : dominatesMask H D) (hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1)
    (ban : NoInnerDefect H D w h) (x y : Int)
    (hx : 0≤x) (hx' : x+1<(w:Int)) (hy : 0≤y) (hy' : y+1<(h:Int)) :
    hEdge D x y+hEdge D x (y+1)+vEdge D x y+vEdge D (x+1) y≠3 := by
  have b1:=hEdge_bit H D hs hu x y
  have b2:=hEdge_bit H D hs hu x (y+1)
  have b3:=vEdge_bit H D hs hu x y
  have b4:=vEdge_bit H D hs hu (x+1) y
  by_cases a : (x,y)∈H
  · by_cases b : (x+1,y)∈H
    · by_cases c : (x+1,y+1)∈H
      · by_cases d : (x,y+1)∈H
        · exact exact_no_three H D hs hd hu x y a b c d
        · have e1:=hEdge_missing_zero H D w h hs ban x (y+1) hx hx' (by omega) hy' (Or.inl d)
          have e2:=vEdge_missing_zero H D w h hs ban x y hx (by omega) hy hy' (Or.inr d)
          omega
      · have e1:=hEdge_missing_zero H D w h hs ban x (y+1) hx hx' (by omega) hy' (Or.inr c)
        have e2:=vEdge_missing_zero H D w h hs ban (x+1) y (by omega) hx' hy hy' (Or.inr c)
        omega
    · have e1:=hEdge_missing_zero H D w h hs ban x y hx hx' hy (by omega) (Or.inr b)
      have e2:=vEdge_missing_zero H D w h hs ban (x+1) y (by omega) hx' hy hy' (Or.inl b)
      omega
  · have e1:=hEdge_missing_zero H D w h hs ban x y hx hx' hy (by omega) (Or.inl a)
    have e2:=vEdge_missing_zero H D w h hs ban x y hx (by omega) hy hy' (Or.inl a)
    omega

/-- Every coarse point of the bounding rectangle is present. -/
def Full (H : Finset Cell) (w h : Nat) : Prop :=
  ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) → (x,y)∈H

theorem routing_frame_west (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (west : (0,1)∈D) :
    Routing (w:Int) (h:Int) (hEdge D) (vEdge D) := by
  obtain ⟨hA,hE⟩:=frame_small_budget H D w h F hs hd small
  have hu : ∀ p∈maskPorts H, (hitNeighbors D p).card=1 :=
    fun p hp => port_count_one H D hd hE p hp
  have hw:=F.wide
  have hh:=F.tall
  obtain ⟨⟨bx,byy⟩,hb,hba⟩:=frame_selected H D w h F hs hd hE .bottom
  have db:=frameA_degree H w h F _ _ (hs hb) hba
  have dw:=frame_outer_degree H w h F 0 1 (hs west) (by omega)
  have hby : byy=3*(h:Int)-1 ∨ byy=3*(h:Int)-2 := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hba
    omega
  have hwb : ((0,1):Cell)≠(bx,byy) := by
    simp [Prod.mk.injEq]
    omega
  have noThird : ∀ q∈D, (maskPortNeighbors H q).card=1 → q=(0,1) ∨ q=(bx,byy) := by
    intro q hq dq
    by_cases hq1 : q=(0,1)
    · exact Or.inl hq1
    by_cases hq2 : q=(bx,byy)
    · exact Or.inr hq2
    exact False.elim (mask_three_defects H D (0,1) (bx,byy) q west hb hq hwb
      (Ne.symm hq1) (Ne.symm hq2) dw db dq hA)
  obtain ⟨⟨rx,ry⟩,hr,hra⟩:=frame_selected H D w h F hs hd hE .right
  have dr:=frameA_degree H w h F _ _ (hs hr) hra
  have rb : ((rx,ry):Cell)=(bx,byy) := by
    rcases noThird _ hr dr with e|e
    · have hrx : rx=0 ∧ ry=1 := by simpa [Prod.mk.injEq] using e
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hra
      omega
    · exact e
  have hbr : frameA .right w h (bx,byy) := by simpa only [rb] using hra
  have bcoord : (bx=3*(w:Int)-1 ∧ byy=3*(h:Int)-2) ∨
      (bx=3*(w:Int)-2 ∧ byy=3*(h:Int)-1) := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hba hbr
    omega
  have outside : ∀ x y : Int, (x<0 ∨ 3*(w:Int)≤x ∨ y<0 ∨ 3*(h:Int)≤y) →
      sel D x y=0 := by
    intro x y ho
    apply sel_zero
    intro hd'
    have bb:=frame_bounds H w h F _ _ (hs hd')
    omega
  have outerZero : ∀ x y : Int,
      ((x=0 ∧ y%3=1) ∨ (x=3*(w:Int)-1 ∧ y%3=1) ∨
       (y=0 ∧ x%3=1) ∨ (y=3*(h:Int)-1 ∧ x%3=1)) →
      ((x,y):Cell)≠(0,1) → ((x,y):Cell)≠(bx,byy) → sel D x y=0 := by
    intro x y ho h1 h2
    apply sel_zero
    intro hm
    rcases noThird _ hm (frame_outer_degree H w h F _ _ (hs hm) ho) with e|e
    · exact h1 e
    · exact h2 e
  have ban : NoInnerDefect H D w h := by
    intro x y hp deg
    rcases noThird _ hp deg with e|e
    · have c : x=0 ∧ y=1 := by simpa [Prod.mk.injEq] using e
      omega
    · have c : x=bx ∧ y=byy := by simpa [Prod.mk.injEq] using e
      omega
  refine ⟨by omega,by omega,hEdge_bit H D hs hu,vEdge_bit H D hs hu,?_,?_,?_,?_,?_,?_,?_⟩
  · exact balance_over_frame H D w h F hs hu ban
  · exact no_three_over_frame H D w h hs hd hu ban
  · change sel D (-1) 1+sel D 0 1=1
    rw [outside _ _ (by omega),sel_of_mem _ _ _ west]
  · intro y hy hy'
    change sel D (-1) (3*y+1)+sel D 0 (3*y+1)=0
    rw [outside _ _ (by omega),outerZero _ _ (by omega)
      (by simp [Prod.mk.injEq]; omega) (by simp [Prod.mk.injEq]; omega)]
  · intro x hx hx'
    change sel D (3*x+1) (-1)+sel D (3*x+1) 0=0
    rw [outside _ _ (by omega),outerZero _ _ (by omega)
      (by simp [Prod.mk.injEq]) (by simp [Prod.mk.injEq]; omega)]
  · intro y hy hy'
    unfold hEdge
    have e1 : 3*((w:Int)-1)+2=3*(w:Int)-1 := by omega
    have e2 : 3*((w:Int)-1)+3=3*(w:Int) := by omega
    rw [e1,e2,outerZero _ _ (by omega)
      (by simp [Prod.mk.injEq]; omega) (by simp [Prod.mk.injEq]; omega),
      outside _ _ (by omega)]
  · intro x hx hx'
    unfold vEdge
    have e1 : 3*((h:Int)-1)+2=3*(h:Int)-1 := by omega
    have e2 : 3*((h:Int)-1)+3=3*(h:Int) := by omega
    rw [e1,e2,outerZero _ _ (by omega)
      (by simp [Prod.mk.injEq]; omega) (by simp [Prod.mk.injEq]; omega),
      outside _ _ (by omega)]

theorem full_norm (H : Finset Cell) (w h : Nat) (full : Full H w h) (fx fy sw : Bool) :
    Full (normSet (w:Int) (h:Int) fx fy sw H) (newW sw w h) (newH sw w h) := by
  intro x y hx hx' hy hy'
  apply (norm_mem _ _ _ _ _ _ _).mpr
  cases fx <;> cases fy <;> cases sw <;>
    simp [denorm,newW,newH] at hx' hy' ⊢ <;> apply full <;> omega

theorem frame_small_normalized (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) (fx sw : Bool)
    (west : denorm (3*(w:Int)) (3*(h:Int)) fx false sw (0,1)∈D) :
    w≤h+1 ∧ h≤w+1 := by
  let H' := normSet (w:Int) (h:Int) fx false sw H
  let D' := normSet (3*(w:Int)) (3*(h:Int)) fx false sw D
  have hs' : D'⊆block H' := norm_sub H D _ _ fx false sw hs
  have hd' : dominatesMask H' D' := norm_dom H D _ _ fx false sw hd
  have small' : D'.card≤2*H'.card+1 := by simpa [H',D',norm_card] using small
  have west' : ((0,1):Cell)∈D' := (norm_mem _ _ _ _ _ _ _).mpr west
  have F' := norm_frame H w h F fx false sw
  have R := routing_frame_west H' D' _ _ F' hs' hd' small' west'
  have ha := aspect _ _ _ _ R
  cases sw <;> simp [newW,newH] at ha <;> omega

theorem top_corner_defect (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (small : D.card≤2*H.card+1) :
    (0,1)∈D ∨ (1,0)∈D ∨ (3*(w:Int)-1,1)∈D ∨ (3*(w:Int)-2,0)∈D := by
  obtain ⟨hA,hE⟩:=frame_small_budget H D w h F hs hd small
  obtain ⟨⟨tx,ty⟩,ht,hta⟩:=frame_selected H D w h F hs hd hE .top
  obtain ⟨⟨bx,byy⟩,hb,hba⟩:=frame_selected H D w h F hs hd hE .bottom
  obtain ⟨⟨lx,ly⟩,hl,hla⟩:=frame_selected H D w h F hs hd hE .left
  obtain ⟨⟨rx,ry⟩,hr,hra⟩:=frame_selected H D w h F hs hd hE .right
  have td:=frameA_degree H w h F _ _ (hs ht) hta
  have bd:=frameA_degree H w h F _ _ (hs hb) hba
  have hw:=F.wide
  have hh:=F.tall
  have htb : ((tx,ty):Cell)≠(bx,byy) := by
    intro he
    have hy := congrArg Prod.snd he
    dsimp at hy
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hta hba
    omega
  have hlr : ((lx,ly):Cell)≠(rx,ry) := by
    intro he
    have hx := congrArg Prod.fst he
    dsimp at hx
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hla hra
    omega
  have which : ∀ p∈D, (maskPortNeighbors H p).card=1 → p=(tx,ty) ∨ p=(bx,byy) := by
    intro p hp pd
    by_cases e : p=(tx,ty)
    · exact Or.inl e
    by_cases e' : p=(bx,byy)
    · exact Or.inr e'
    exact False.elim (mask_three_defects H D (tx,ty) (bx,byy) p ht hb hp htb
      (Ne.symm e) (Ne.symm e') td bd pd hA)
  rcases which _ hl (frameA_degree H w h F _ _ (hs hl) hla) with le|le
  · have htl : frameA .left w h (tx,ty) := by simpa only [le] using hla
    have coord : ((tx,ty):Cell)=(0,1) ∨ (tx,ty)=(1,0) := by
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hta htl ⊢
      omega
    rcases coord with e|e
    · exact Or.inl (e ▸ ht)
    · exact Or.inr (Or.inl (e ▸ ht))
  · have re : ((rx,ry):Cell)=(tx,ty) := by
      rcases which _ hr (frameA_degree H w h F _ _ (hs hr) hra) with e|e
      · exact e
      · exact False.elim (hlr (le.trans e.symm))
    have htr : frameA .right w h (tx,ty) := by simpa only [re] using hra
    have coord : ((tx,ty):Cell)=(3*(w:Int)-1,1) ∨ (tx,ty)=(3*(w:Int)-2,0) := by
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hta htr ⊢
      omega
    rcases coord with e|e
    · exact Or.inr (Or.inr (Or.inl (e ▸ ht)))
    · exact Or.inr (Or.inr (Or.inr (e ▸ ht)))

theorem frame_small_aspect (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D)
    (small : D.card≤2*H.card+1) : w≤h+1 ∧ h≤w+1 := by
  rcases top_corner_defect H D w h F hs hd small with e|e|e|e
  · exact frame_small_normalized H D w h F hs hd small false false (by simpa [denorm] using e)
  · exact frame_small_normalized H D w h F hs hd small false true (by simpa [denorm] using e)
  · exact frame_small_normalized H D w h F hs hd small true false (by simpa [denorm] using e)
  · apply frame_small_normalized H D w h F hs hd small true true
    have eq : denorm (3*(w:Int)) (3*(h:Int)) true false true (0,1)=(3*(w:Int)-2,0) := by
      simp [denorm,Prod.mk.injEq]; omega
    rwa [eq]

/-- Exact domination and independent domination for every elongated full rectangle. -/
theorem full_elongated_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (full : Full H w h) (elongated : w+1<h ∨ h+1<w) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+2≤D.card) ∧
      ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+2 := by
  constructor
  · intro D hs hd
    by_contra hn
    have ha := frame_small_aspect H D w h F hs hd (by omega)
    omega
  · have holes : oddHoles H w h := by
      intro x y hx hx' hy hy' hn
      exact False.elim (hn (full _ _ hx hx' hy hy'))
    refine ⟨coverMask H,coverMask_subset H,coverMask_dominates H,coverMask_independent H,?_⟩
    rw [coverMask_card,odd_sources H w h F holes,odd_sinks H w h F holes]
    simp

theorem frame_elongated_lower (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (elongated : w+1<h ∨ h+1<w) (hs : D⊆block H) (hd : dominatesMask H D) :
    2*H.card+2≤D.card := by
  by_contra hn
  have ha:=frame_small_aspect H D w h F hs hd (by omega)
  omega

/-- Elongated framed masks need no blocked-corner hypothesis at all. -/
theorem frame_elongated_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (elongated : w+1<h ∨ h+1<w)
    (extrema : (sources H).card+(sinks H).card=2) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+2≤D.card) ∧
      ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+2 := by
  constructor
  · intro D hs hd
    exact frame_elongated_lower H D w h F elongated hs hd
  · refine ⟨coverMask H,coverMask_subset H,coverMask_dominates H,coverMask_independent H,?_⟩
    rw [coverMask_card]
    omega

theorem frame_elongated_odd_holes (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (elongated : w+1<h ∨ h+1<w) (holes : oddHoles H w h) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+2≤D.card) ∧
      ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+2 := by
  apply frame_elongated_exact H w h F elongated
  rw [odd_sources H w h F holes,odd_sinks H w h F holes]
  simp

#print axioms frame_elongated_lower
#print axioms frame_elongated_exact
#print axioms frame_elongated_odd_holes

#print axioms unmatched_port_degree
#print axioms routing_frame_west
#print axioms frame_small_aspect
#print axioms full_elongated_exact

#print axioms exact_block_balance
#print axioms exact_no_three

#print axioms no_three_local
#print axioms route_prefix
#print axioms aspect
end PerforatedGridProofFrontier

end
