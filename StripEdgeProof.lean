module

public import StripPlain

@[expose] public section

namespace PerforatedGridProofStripEdgeProof
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripBits PerforatedGridProofStripTrace PerforatedGridProofStripEnum

/-- Distinct input choices cannot produce duplicate output-choice keys. -/
theorem filterMap_key_nodup {α β : Type} (xs : List α) (f : α→Option β) (g : β→α)
    (key : ∀ a b,f a=some b → g b=a) (nd : xs.Nodup) :
    ((xs.filterMap f).map g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have nd' := List.nodup_cons.mp nd
    cases he:f a with
    | none => simpa [List.filterMap_cons,he] using ih nd'.2
    | some b =>
      simp only [List.filterMap_cons,he,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd'.2⟩
      intro hm
      obtain ⟨z,hz,hg⟩:=List.mem_map.mp hm
      obtain ⟨k,hk,hf⟩:=List.mem_filterMap.mp hz
      have aeq:k=a := (key k z hf).symm.trans (hg.trans (key a b he))
      exact nd'.1 (aeq ▸ hk)

theorem edge_choice_nodup (W row next : Nat) (ind : Bool) (norm : Int) (p : Key) :
    ((edges W row next ind norm p).map (fun e=>e.1.1)).Nodup := by
  change (((List.range (2^W)).filterMap (edgeChoice W row next ind norm p)).map (fun e=>e.1.1)).Nodup
  apply filterMap_key_nodup
  · intro a e h
    rcases e with ⟨q,c⟩
    exact congrArg Prod.fst ((choice_exact W row next ind norm p a q c).mp h).2.1
  · exact List.nodup_range

/-- Complete equivalence of each enumerated edge to the original finite-set
    local transition, including pending row and exact objective increment. -/
theorem edge_legal (W row next : Nat) (ind : Bool) (norm : Int) (p q : Key) (c : Int)
    (hr:row<2^W) (hn:next<2^W) (hp:p.1<2^W) (hd:p.2<2^W) :
    (q,c)∈edges W row next ind norm p ↔
      q.1<2^W ∧ q.2<2^W ∧
      legal (bits W row) (bits W next) ind (bits W p.1,bits W p.2)
        (bits W q.1,bits W q.2) ∧
      c=((bits W q.1).card:Int)-norm := by
  rw [edges_exact,choice_exact]
  constructor
  · rintro ⟨hc,hlegal,eq,hcost⟩
    have hu:q.2=unmetMask row p.1 q.1 := congrArg Prod.snd eq
    refine ⟨hc,hu ▸ unmet_bound W row p.1 q.1 hr,?_,?_⟩
    · rw [hu]
      exact (transition_bits W row next p.1 p.2 q.1 ind hr hn hp hd hc).mp hlegal
    · simpa only [countBits_card] using hcost
  · rintro ⟨hc,hq,hlegal,hcost⟩
    have eqbits : bits W q.2 = bits W (unmetMask row p.1 q.1) := by
      have he := hlegal.2.2.2.1
      rw [unmet_exact W row p.1 q.1 hr hp hc]
      exact he
    have hu := bits_injective_bounded W q.2 (unmetMask row p.1 q.1) hq
      (unmet_bound W row p.1 q.1 hr) eqbits
    refine ⟨hc,?_,Prod.ext rfl hu,?_⟩
    · rw [hu] at hlegal
      exact (transition_bits W row next p.1 p.2 q.1 ind hr hn hp hd hc).mpr hlegal
    · simpa only [countBits_card] using hcost

#print axioms edge_choice_nodup
#print axioms edge_legal
end PerforatedGridProofStripEdgeProof

end
