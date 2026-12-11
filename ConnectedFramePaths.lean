module

public import ConnectedFrameGeometry

@[expose] public section

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

inductive Walk (H : Finset Cell) (p : Cell) : Cell → Prop
  | nil : p∈H → Walk H p p
  | step {q r : Cell} : Walk H p q → r∈H → adjacent q r → Walk H p r

theorem Walk.mono {H K : Finset Cell} {p q : Cell} (w : Walk H p q) (hs : H⊆K) :
    Walk K p q := by
  induction w with
  | nil hp => exact .nil (hs hp)
  | step w hr ha ih => exact .step ih (hs hr) ha

theorem Walk.trans {H : Finset Cell} {p q r : Cell} (a : Walk H p q) (b : Walk H q r) :
    Walk H p r := by
  induction b with
  | nil => exact a
  | step w hr ha ih => exact .step ih hr ha

theorem move_adj (a b : Int) (p q : Cell) :
    adjacent (move a b p) (move a b q) ↔ adjacent p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [move,adjacent]
  omega

theorem Walk.translate {H : Finset Cell} {p q : Cell} (w : Walk H p q) (a b : Int) :
    Walk (moved a b H) (move a b p) (move a b q) := by
  induction w with
  | nil hp => exact .nil (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  | step w hr ha ih => exact .step ih (Finset.mem_image.mpr ⟨_,hr,rfl⟩) ((move_adj a b _ _).mpr ha)

theorem lineY (H : Finset Cell) (x : Int) (k : Nat)
    (h : ∀ i≤k,(x,(i:Int))∈H) : Walk H (x,0) (x,(k:Int)) := by
  induction k with
  | zero => exact .nil (h 0 (by omega))
  | succ k ih =>
    apply Walk.step (ih (fun i hi=>h i (by omega))) (h (k+1) (by omega))
    simp [adjacent]
theorem lineX (H : Finset Cell) (y : Int) (k : Nat)
    (h : ∀ i≤k,((i:Int),y)∈H) : Walk H (0,y) ((k:Int),y) := by
  induction k with
  | zero => exact .nil (h 0 (by omega))
  | succ k ih =>
    apply Walk.step (ih (fun i hi=>h i (by omega))) (h (k+1) (by omega))
    simp [adjacent]

theorem perimeter_walk (n : Nat) (x y : Int) (hp:(x,y)∈perimeter n) :
    Walk (perimeter n) (0,0) (x,y) := by
  have h:=(perimeter_mem n x y).mp hp
  have hx:(x.toNat:Int)=x := by omega
  have hy:(y.toNat:Int)=y := by omega
  rcases h.2.2.2.2 with he|he|he|he
  · subst x
    rw [←hy]
    apply lineY
    intro i hi
    apply (perimeter_mem n _ _).mpr
    omega
  · subst x
    have top:Walk (perimeter n) (0,0) (10,0) := by
      apply lineX (k:=10)
      intro i hi
      apply (perimeter_mem n _ _).mpr
      omega
    apply top.trans
    rw [←hy]
    apply lineY
    intro i hi
    apply (perimeter_mem n _ _).mpr
    omega
  · subst y
    rw [←hx]
    apply lineX
    intro i hi
    apply (perimeter_mem n _ _).mpr
    omega
  · have left:Walk (perimeter n) (0,0) (0,y) := by
      rw [←hy]
      apply lineY
      intro i hi
      apply (perimeter_mem n _ _).mpr
      omega
    apply left.trans
    rw [←hx]
    apply lineX
    intro i hi
    apply (perimeter_mem n _ _).mpr
    omega

theorem walk0_1 : Walk PerforatedGridProofFrameGap.H (0,1) (0,1) := .nil (by decide)
theorem walk0_2 : Walk PerforatedGridProofFrameGap.H (0,1) (0,2) := .step walk0_1 (by decide) (by simp [adjacent])
theorem walk0_0 : Walk PerforatedGridProofFrameGap.H (0,1) (0,0) := .step walk0_1 (by decide) (by simp [adjacent])
theorem walk1_2 : Walk PerforatedGridProofFrameGap.H (0,1) (1,2) := .step walk0_2 (by decide) (by simp [adjacent])
theorem walk0_3 : Walk PerforatedGridProofFrameGap.H (0,1) (0,3) := .step walk0_2 (by decide) (by simp [adjacent])
theorem walk1_0 : Walk PerforatedGridProofFrameGap.H (0,1) (1,0) := .step walk0_0 (by decide) (by simp [adjacent])
theorem walk2_2 : Walk PerforatedGridProofFrameGap.H (0,1) (2,2) := .step walk1_2 (by decide) (by simp [adjacent])
theorem walk0_4 : Walk PerforatedGridProofFrameGap.H (0,1) (0,4) := .step walk0_3 (by decide) (by simp [adjacent])
theorem walk2_0 : Walk PerforatedGridProofFrameGap.H (0,1) (2,0) := .step walk1_0 (by decide) (by simp [adjacent])
theorem walk3_2 : Walk PerforatedGridProofFrameGap.H (0,1) (3,2) := .step walk2_2 (by decide) (by simp [adjacent])
theorem walk0_5 : Walk PerforatedGridProofFrameGap.H (0,1) (0,5) := .step walk0_4 (by decide) (by simp [adjacent])
theorem walk3_0 : Walk PerforatedGridProofFrameGap.H (0,1) (3,0) := .step walk2_0 (by decide) (by simp [adjacent])
theorem walk3_3 : Walk PerforatedGridProofFrameGap.H (0,1) (3,3) := .step walk3_2 (by decide) (by simp [adjacent])
theorem walk0_6 : Walk PerforatedGridProofFrameGap.H (0,1) (0,6) := .step walk0_5 (by decide) (by simp [adjacent])
theorem walk4_0 : Walk PerforatedGridProofFrameGap.H (0,1) (4,0) := .step walk3_0 (by decide) (by simp [adjacent])
theorem walk4_3 : Walk PerforatedGridProofFrameGap.H (0,1) (4,3) := .step walk3_3 (by decide) (by simp [adjacent])
theorem walk3_4 : Walk PerforatedGridProofFrameGap.H (0,1) (3,4) := .step walk3_3 (by decide) (by simp [adjacent])
theorem walk0_7 : Walk PerforatedGridProofFrameGap.H (0,1) (0,7) := .step walk0_6 (by decide) (by simp [adjacent])
theorem walk5_0 : Walk PerforatedGridProofFrameGap.H (0,1) (5,0) := .step walk4_0 (by decide) (by simp [adjacent])
theorem walk4_4 : Walk PerforatedGridProofFrameGap.H (0,1) (4,4) := .step walk4_3 (by decide) (by simp [adjacent])
theorem walk2_4 : Walk PerforatedGridProofFrameGap.H (0,1) (2,4) := .step walk3_4 (by decide) (by simp [adjacent])
theorem walk3_5 : Walk PerforatedGridProofFrameGap.H (0,1) (3,5) := .step walk3_4 (by decide) (by simp [adjacent])
theorem walk1_7 : Walk PerforatedGridProofFrameGap.H (0,1) (1,7) := .step walk0_7 (by decide) (by simp [adjacent])
theorem walk6_0 : Walk PerforatedGridProofFrameGap.H (0,1) (6,0) := .step walk5_0 (by decide) (by simp [adjacent])
theorem walk2_7 : Walk PerforatedGridProofFrameGap.H (0,1) (2,7) := .step walk1_7 (by decide) (by simp [adjacent])
theorem walk6_1 : Walk PerforatedGridProofFrameGap.H (0,1) (6,1) := .step walk6_0 (by decide) (by simp [adjacent])
theorem walk3_7 : Walk PerforatedGridProofFrameGap.H (0,1) (3,7) := .step walk2_7 (by decide) (by simp [adjacent])
theorem walk6_2 : Walk PerforatedGridProofFrameGap.H (0,1) (6,2) := .step walk6_1 (by decide) (by simp [adjacent])
theorem walk4_7 : Walk PerforatedGridProofFrameGap.H (0,1) (4,7) := .step walk3_7 (by decide) (by simp [adjacent])
theorem walk6_3 : Walk PerforatedGridProofFrameGap.H (0,1) (6,3) := .step walk6_2 (by decide) (by simp [adjacent])
theorem walk5_7 : Walk PerforatedGridProofFrameGap.H (0,1) (5,7) := .step walk4_7 (by decide) (by simp [adjacent])
theorem walk6_4 : Walk PerforatedGridProofFrameGap.H (0,1) (6,4) := .step walk6_3 (by decide) (by simp [adjacent])
theorem walk6_7 : Walk PerforatedGridProofFrameGap.H (0,1) (6,7) := .step walk5_7 (by decide) (by simp [adjacent])
theorem walk6_5 : Walk PerforatedGridProofFrameGap.H (0,1) (6,5) := .step walk6_4 (by decide) (by simp [adjacent])
theorem walk6_6 : Walk PerforatedGridProofFrameGap.H (0,1) (6,6) := .step walk6_7 (by decide) (by simp [adjacent])

theorem local_walk (p : Cell) (hp:p∈PerforatedGridProofFrameGap.H) : Walk PerforatedGridProofFrameGap.H (0,1) p := by
  rcases p with ⟨x,y⟩
  simp only [PerforatedGridProofFrameGap.H,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> first | exact walk0_1 | exact walk0_2 | exact walk0_0 | exact walk1_2 | exact walk0_3 | exact walk1_0 | exact walk2_2 | exact walk0_4 | exact walk2_0 | exact walk3_2 | exact walk0_5 | exact walk3_0 | exact walk3_3 | exact walk0_6 | exact walk4_0 | exact walk4_3 | exact walk3_4 | exact walk0_7 | exact walk5_0 | exact walk4_4 | exact walk2_4 | exact walk3_5 | exact walk1_7 | exact walk6_0 | exact walk2_7 | exact walk6_1 | exact walk3_7 | exact walk6_2 | exact walk4_7 | exact walk6_3 | exact walk5_7 | exact walk6_4 | exact walk6_7 | exact walk6_5 | exact walk6_6

theorem family_connected (n : Nat) (p : Cell) (hp:p∈family n) :
    Walk (family n) (0,0) p := by
  have fsub:perimeter n⊆family n :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have csub:connectors n⊆family n :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have con (j : Nat) (hj:j<n) : Walk (family n) (0,0) (1,start j+1) := by
    have f:(0,start j+1)∈perimeter n := by
      apply (perimeter_mem n _ _).mpr
      unfold start
      omega
    exact .step ((perimeter_walk n _ _ f).mono fsub)
      (csub ((connectors_mem n _ _).mpr ⟨j,hj,rfl,rfl⟩))
      (by simp [adjacent])
  rcases Finset.mem_union.mp hp with hr|hm
  · rcases Finset.mem_union.mp hr with hf|hc
    · rcases p with ⟨x,y⟩
      exact (perimeter_walk n x y hf).mono fsub
    · rcases p with ⟨x,y⟩
      obtain ⟨j,hj,rfl,rfl⟩:=(connectors_mem n x y).mp hc
      exact con j hj
  · obtain ⟨j,hj,hjm⟩:=(modules_mem n p).mp hm
    have msub:module j⊆family n := by
      intro q hq
      exact Finset.mem_union.mpr (Or.inr ((modules_mem n q).mpr ⟨j,hj,hq⟩))
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hjm
    have entry:(2,start j+1)∈module j := by
      apply (module_mem j _ _).mpr
      have e:start j+1-start j=1 := by omega
      rw [e]
      decide
    have enter:Walk (family n) (0,0) (2,start j+1) :=
      .step (con j hj) (msub entry) (by simp [adjacent])
    have rest:=((local_walk q hq).translate 2 (start j)).mono msub
    have e:move 2 (start j) (0,1)=(2,start j+1) := by simp [move]; omega
    rw [e] at rest
    exact enter.trans rest

#print axioms family_connected
end PerforatedGridProofConnectedFrame

end
