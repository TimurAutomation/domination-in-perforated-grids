module

public import StripFinal
public import StripPlainNumeric
public import StripPlainOrdinary
public import StripWidthTwo

@[expose] public section

namespace PerforatedGridProofStripResults
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStripFinal PerforatedGridProofStripInverse PerforatedGridProofStripGraph PerforatedGridProofStripEnum

open Classical in
/-- All three clauses state the result directly for vertex subsets of the
    original eight-cell-per-block rectangle, without any path assumptions. -/
noncomputable def exactResult (H : Finset Cell) (ind : Bool) (k : Nat) (n : Nat) : Prop :=
  (∃ D : Finset Cell,D⊆block H ∧ dominatesMask H D ∧ (ind=true → independent D) ∧ D.card=k) ∧
  (∀ D : Finset Cell,D⊆block H → dominatesMask H D → (ind=true → independent D) → k≤D.card) ∧
  (( (block H).powerset.filter (fun D => dominatesMask H D ∧ (ind=true → independent D) ∧ D.card=k))).card=n

theorem transfer (H : Finset Cell) (w h : Nat) (ind : Bool) (hh:0<h)
    (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (n : Nat) (cert:observe (run w ind h)=some (2,n)) :
    exactResult H ind (2*w*h+2) n := by
  classical
  unfold exactResult
  have v:=vertices_original H w h full
  obtain ⟨exist,lower,cnt⟩:=graph_optimum w h ind hh 2 n cert
  unfold isCover at exist lower
  rw [v] at exist lower
  refine ⟨?_,?_,?_⟩
  · obtain ⟨D,⟨sub,dom,indep⟩,card⟩:=exist
    exact ⟨D,sub,dom,indep,by exact_mod_cast (show (D.card:Int)=((2*w*h+2:Nat):Int) by push_cast; omega)⟩
  · intro D sub dom indep
    have e:=lower D ⟨sub,dom,indep⟩
    have r:((2*w*h+2:Nat):Int)≤(D.card:Int) := by push_cast; omega
    exact_mod_cast r
  · have eq : ((coverSets w h ind).filter (fun D=>(D.card:Int)=2+2*(w:Int)*(h:Int))) =
        ((block H).powerset.filter (fun D=>dominatesMask H D ∧ (ind=true → independent D) ∧ D.card=2*w*h+2)) := by
      ext D
      simp only [Finset.mem_filter,mem_coverSets,Finset.mem_powerset,isCover,v]
      constructor
      · rintro ⟨⟨sub,dom,inde⟩,card⟩
        exact ⟨sub,dom,inde,by exact_mod_cast (show (D.card:Int)=((2*w*h+2:Nat):Int) by push_cast; omega)⟩
      · rintro ⟨sub,dom,inde,card⟩
        exact ⟨⟨sub,dom,inde⟩,by rw [card]; push_cast; omega⟩
    rw [←eq]
    exact cnt

theorem width_one_independent (H : Finset Cell) (h : Nat) (hh:4≤h)
    (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<1 ∧ 0≤y ∧ y<(h:Int)) :
    exactResult H true (2*h+2) 18 := by
  have r:=transfer H 1 h true (by omega) full 18 (PerforatedGridProofStripPlainNumeric.all1 h hh)
  simpa using r

theorem width_one_ordinary (H : Finset Cell) (h : Nat) (hh:4≤h)
    (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<1 ∧ 0≤y ∧ y<(h:Int)) :
    exactResult H false (2*h+2) 98 := by
  have r:=transfer H 1 h false (by omega) full 98 (PerforatedGridProofStripPlainOrdinary.all h hh)
  simpa using r

theorem width_two_independent (H : Finset Cell) (h : Nat) (hh:5≤h)
    (full:∀ x y : Int,(x,y)∈H ↔ 0≤x ∧ x<2 ∧ 0≤y ∧ y<(h:Int)) :
    exactResult H true (4*h+2) 128 := by
  have r:=transfer H 2 h true (by omega) full 128 (PerforatedGridProofStripWidthTwo.all h hh)
  simpa using r

#print axioms transfer
#print axioms width_one_independent
#print axioms width_one_ordinary
#print axioms width_two_independent
end PerforatedGridProofStripResults

end
