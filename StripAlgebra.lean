module

public import Geometry

@[expose] public section

namespace PerforatedGridProofStrip
abbrev Score := Option (Int × Nat)

/-- Nothing means no feasible prefix; otherwise minimum and multiplicity. -/
def merge (a b : Score) : Score :=
  match a,b with
  | none,b => b
  | a,none => a
  | some (x,n),some (y,m) =>
    if x<y then some (x,n) else if y<x then some (y,m) else some (x,n+m)

def shift (d : Int) (s : Score) : Score :=
  s.map (fun p => (p.1+d,p.2))

theorem merge_none (a : Score) : merge a none=a := by cases a <;> rfl

theorem merge_assoc (a b c : Score) : merge (merge a b) c=merge a (merge b c) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      cases c with
      | none => simp only [merge_none]
      | some c =>
        rcases a with ⟨x,n⟩
        rcases b with ⟨y,m⟩
        rcases c with ⟨z,k⟩
        by_cases xy : x<y <;> by_cases yx : y<x <;>
          by_cases xz : x<z <;> by_cases zx : z<x <;>
          by_cases yz : y<z <;> by_cases zy : z<y <;>
          simp [merge,xy,yx,xz,zx,yz,zy,Prod.mk.injEq] <;> omega

theorem shift_merge (d : Int) (a b : Score) :
    shift d (merge a b)=merge (shift d a) (shift d b) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      rcases a with ⟨x,n⟩
      rcases b with ⟨y,m⟩
      simp only [merge,shift,Option.map]
      by_cases xy : x<y
      · have xy' : x+d<y+d := by omega
        simp [xy,xy']
      · by_cases yx : y<x
        · have xy' : ¬ x+d<y+d := by omega
          have yx' : y+d<x+d := by omega
          simp [xy,yx,xy',yx']
        · have xy' : ¬ x+d<y+d := by omega
          have yx' : ¬ y+d<x+d := by omega
          simp [xy,yx,xy',yx']

/-- Exact min/count of a list of path weights, retaining distinct paths
    even when their weights coincide. -/
def score : List Int → Score
  | [] => none
  | x::xs => merge (some (x,1)) (score xs)

theorem score_append (xs ys : List Int) :
    score (xs++ys)=merge (score xs) (score ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,score,ih,merge_assoc]

theorem score_shift (xs : List Int) (d : Int) :
    score (xs.map (fun x=>x+d))=shift d (score xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,score,ih,shift_merge]
    rfl

/-- Extending prefixes along one edge adds a fixed cost. Merging two
    disjoint incoming families is exact on minima and multiplicities. -/
theorem merge_prefix_families (xs ys : List Int) (a b : Int) :
    score ((xs.map (fun x=>x+a))++(ys.map (fun y=>y+b))) =
      merge (shift a (score xs)) (shift b (score ys)) := by
  rw [score_append,score_shift,score_shift]

theorem fixed_tail {α : Type} (T : α→α) (v : Nat→α) (b : Nat)
    (step : ∀ n, v (n+1)=T (v n)) (fixed : v (b+1)=v b) :
    ∀ t, v (b+t)=v b := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have e : b+(t+1)=b+t+1 := by omega
    rw [e,step,ih,←step,fixed]

/-- A fixed point of the FULL normalized state, not merely its terminal
    cost, implies permanent equality of every observation of that state. -/
theorem terminal_stabilization {α β : Type} (T : α→α) (v : Nat→α) (obs : α→β)
    (b : Nat) (step : ∀ n, v (n+1)=T (v n)) (fixed : v (b+1)=v b) :
    ∀ n≥b, obs (v n)=obs (v b) := by
  intro n hn
  have e:=fixed_tail T v b step fixed (n-b)
  have eq : b+(n-b)=n := by omega
  rw [eq] at e
  rw [e]

#print axioms merge_prefix_families
#print axioms terminal_stabilization
end PerforatedGridProofStrip

end
