module

public import StripInverse
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace PerforatedGridProofStripFinal
open PerforatedGridProofGeometry PerforatedGridProofGeneral PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripDP PerforatedGridProofStripBridge PerforatedGridProofStripTrace PerforatedGridProofStripBits PerforatedGridProofStripHistory PerforatedGridProofStripIndex PerforatedGridProofStripEdgeProof PerforatedGridProofStripGraph PerforatedGridProofStripInverse PerforatedGridProofStripTable PerforatedGridProofStripEnum

theorem edge_sum (es : List Edge) :
    (es.map Prod.snd).sum=∑ i ∈ Finset.range es.length,(atEdge es i).2 := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Finset.sum_range_succ',ih]
    simp only [atEdge_zero,atEdge_succ]
    omega

theorem norm_sum (w : Nat) (ind : Bool) (h : Nat) :
    (∑ i ∈ Finset.range (3*h),(phaseAt w ind i).norm)=2*(w:Int)*(h:Int) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 3*(h+1)=3*h+1+1+1 by omega,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have a:(3*h)%3=0 := by omega
    have b:(3*h+1)%3=1 := by omega
    have c:(3*h+1+1)%3=2 := by omega
    simp [phaseAt,a,b,c,Int.mul_add]

theorem edge_cost (w h : Nat) (ind : Bool) (es : List Edge)
    (hh:0<h) (ha:es∈acceptedHistory w ind h) (i : Nat) (hi:i<3*h) :
    (atEdge es i).2=((pathRows w es i).card:Int)-(phaseAt w ind i).norm := by
  obtain ⟨len,steps,last⟩:=(accepted_iff w ind h es hh).mp ha
  have p:=before_bounds w ind h es steps i hi
  have e:=steps i hi
  exact ((edge_legal (3*w) (rowMask w i) (rowMask w (i+1)) ind _ _ _ _
    (rowMask_bound w _) (rowMask_bound w _) p.1 p.2).mp e).2.2.2

theorem path_weight (w h : Nat) (ind : Bool) (es : List Edge)
    (hh:0<h) (ha:es∈acceptedHistory w ind h) :
    (es.map Prod.snd).sum=((pathCover w h es).card:Int)-2*(w:Int)*(h:Int) := by
  have len:=((accepted_iff w ind h es hh).mp ha).1
  rw [edge_sum,len]
  calc
    _ = ∑ i ∈ Finset.range (3*h),(((pathRows w es i).card:Int)-(phaseAt w ind i).norm) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact edge_cost w h ind es hh ha i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [Finset.sum_sub_distrib,norm_sum]
      unfold pathCover
      rw [assemble_card]
      have castSum (n : Nat) :
          (∑ k ∈ Finset.range n,((pathRows w es k).card:Int)) =
          ((∑ k ∈ Finset.range n,(pathRows w es k).card : Nat):Int) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
          omega
      rw [castSum]

noncomputable def coverSets (w h : Nat) (ind : Bool) : Finset (Finset Cell) := by
  classical
  exact (vertices w h).powerset.filter (isCover w h ind)

theorem mem_coverSets (w h : Nat) (ind : Bool) (D : Finset Cell) :
    D∈coverSets w h ind ↔ isCover w h ind D := by
  classical
  unfold coverSets
  rw [Finset.mem_filter,Finset.mem_powerset]
  exact ⟨fun h=>h.2,fun h=>⟨h.1,h⟩⟩

def coverList (w h : Nat) (ind : Bool) : List (Finset Cell) :=
  (acceptedHistory w ind h).map (pathCover w h)

theorem mem_coverList (w h : Nat) (ind : Bool) (hh:0<h) (D : Finset Cell) :
    D∈coverList w h ind ↔ isCover w h ind D := by
  unfold coverList
  rw [List.mem_map]
  constructor
  · rintro ⟨es,he,rfl⟩
    exact path_cover_valid w ind h es hh he
  · intro hc
    exact ⟨coverEdges w h ind D,coverEdges_accepted w h ind D hc hh,pathCover_coverEdges w h ind D hc⟩

theorem nodup_map_on {α β : Type} (l : List α) (f : α→β) (nd:l.Nodup)
    (inj:∀ a∈l,∀ b∈l,f a=f b → a=b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn:=List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn.2 (fun x hx y hy he=>inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) he)⟩
    intro m
    obtain ⟨b,hb,e⟩:=List.mem_map.mp m
    have eq:=inj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact hn.1 (eq ▸ hb)

theorem coverList_nodup (w h : Nat) (ind : Bool) (hh:0<h) :
    (coverList w h ind).Nodup := by
  unfold coverList
  apply nodup_map_on _ _ (accepted_nodup _ _ _)
  intro a ha b hb eq
  exact pathCover_inj w h ind a b ha hb hh eq

theorem coverList_finset (w h : Nat) (ind : Bool) (hh:0<h) :
    (coverList w h ind).toFinset=coverSets w h ind := by
  ext D
  rw [List.mem_toFinset,mem_coverList w h ind hh,mem_coverSets]

theorem score_map_congr {α : Type} (l : List α) (f g : α→Int)
    (eq:∀ x∈l,f x=g x) : score (l.map f)=score (l.map g) := by
  congr 1
  exact List.map_congr_left eq

/-- Complete graph semantics: the normalized evaluator is the min/count of
    all actual dominating vertex subsets, each occurring exactly once. -/
theorem graph_score_exact (w h : Nat) (ind : Bool) (hh:0<h) :
    observe (run w ind h)=score ((coverList w h ind).map (fun D=>(D.card:Int)-2*(w:Int)*(h:Int))) := by
  rw [observe_histories]
  unfold coverList
  rw [List.map_map]
  apply score_map_congr
  intro es he
  exact path_weight w h ind es hh he

/-- Transfer a numeric certificate to a statement on original graph sets. -/
theorem graph_optimum (w h : Nat) (ind : Bool) (hh:0<h) (c : Int) (n : Nat)
    (cert:observe (run w ind h)=some (c,n)) :
    (∃ D : Finset Cell,isCover w h ind D ∧ (D.card:Int)=c+2*(w:Int)*(h:Int)) ∧
    (∀ D : Finset Cell,isCover w h ind D → c+2*(w:Int)*(h:Int)≤(D.card:Int)) ∧
    ((coverSets w h ind).filter (fun D=>(D.card:Int)=c+2*(w:Int)*(h:Int))).card=n := by
  let L:=coverList w h ind
  let weight:=fun D:Finset Cell=>(D.card:Int)-2*(w:Int)*(h:Int)
  have s:score (L.map weight)=some (c,n) := by rw [←graph_score_exact w h ind hh]; exact cert
  have spec:=score_spec (L.map weight)
  rw [s] at spec
  obtain ⟨hm,hl,hcnt⟩:=spec
  refine ⟨?_,?_,?_⟩
  · obtain ⟨D,hd,he⟩:=List.mem_map.mp hm
    refine ⟨D,(mem_coverList w h ind hh D).mp hd,?_⟩
    dsimp [weight] at he
    omega
  · intro D hd
    have mem:weight D∈L.map weight := List.mem_map.mpr ⟨D,(mem_coverList w h ind hh D).mpr hd,rfl⟩
    have e:=hl (weight D) mem
    dsimp [weight] at e
    omega
  · let test:=fun D:Finset Cell=>decide ((D.card:Int)=c+2*(w:Int)*(h:Int))
    have hlen: (L.filter test).length=((L.map weight).filter (fun x=>x==c)).length := by
      have e : ∀ D : Finset Cell,(weight D==c)=test D := by
        intro D
        unfold weight test
        by_cases eq:(D.card:Int)=c+2*(w:Int)*(h:Int)
        · have z:(D.card:Int)-2*(w:Int)*(h:Int)=c := by omega
          simp [eq,z]
        · have z:(D.card:Int)-2*(w:Int)*(h:Int)≠c := by omega
          simp [eq,z]
      rw [List.filter_map]
      simp only [Function.comp_def,e,List.length_map]
    have nd:(L.filter test).Nodup := List.Nodup.filter _ (coverList_nodup w h ind hh)
    have eq:(L.filter test).toFinset =
        (coverSets w h ind).filter (fun D=>(D.card:Int)=c+2*(w:Int)*(h:Int)) := by
      ext D
      rw [List.mem_toFinset,List.mem_filter,Finset.mem_filter,mem_coverSets,mem_coverList w h ind hh]
      simp [test]
    rw [←eq,List.toFinset_card_of_nodup nd,hlen,←hcnt]

#print axioms path_weight
#print axioms coverList_finset
#print axioms graph_score_exact
#print axioms graph_optimum
end PerforatedGridProofStripFinal

end
