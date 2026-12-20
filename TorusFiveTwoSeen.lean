import TorusFiveForbids

/-! Two different third digits in an exterior block forbid a common
    third digit on four whole rows whose fourth digits are fixed by row. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} {G : Cluster T 2 a} {i j s z : K} {f : K → K}

variable {x h l : K}

def sees (G : Cluster T 2 a) (x h : K) :=
  ∃ (y : I) (v : ℤ), G.Witness y v ∧ (y.val:K)=x ∧ (v:K)=h-G.b

theorem fixed.two_seen (q : G.fixed f) (ht : Valid T)
    (hi : i ∈ G.rows) (u : G.sees x h) (w : G.sees x l) (d : h ≠ l) :
    h ≠ G.b ∧ l ≠ G.b ∧ G.rows.card ≤ 3 := by
  obtain ⟨y,v,p,py,pv⟩ := u
  obtain ⟨z,r,b,bz,br⟩ := w
  have stable : G.StableAt f := by
    by_cases ne : (v:K) ≠ 0
    · exact q.locked_by ht p ne
    apply q.locked_by ht b
    rw [br]
    exact sub_ne_zero.mpr (fun e => d ((sub_eq_zero.mp (pv.symm.trans (not_ne_iff.mp ne))).trans e.symm))
  have hn := q.forbids ht p stable hi
  have ln := q.forbids ht b stable hi
  have dx : x ≠ G.x := py ▸ p.diff
  let s := (v:K)/(x-G.x)
  let t := (r:K)/(x-G.x)
  have st : s ≠ t := by
    intro e
    have tmp := congrArg (fun m => m*(x-G.x)) e
    simp only [s,t,div_mul_cancel₀ _ (sub_ne_zero.mpr dx),pv,br] at tmp
    exact d (sub_left_inj.mp tmp)
  have sn : s ≠ 0 := div_ne_zero hn (sub_ne_zero.mpr dx)
  have tn : t ≠ 0 := div_ne_zero ln (sub_ne_zero.mpr dx)
  have part : Partial G.rows {s,t} f := by
    refine ⟨by simp [sn.symm,tn.symm],?_,fun a ha b hb c hc => q.clean ht ha hb hc⟩
    intro a ha b' hb ab m hm
    rcases mem_insert.mp hm with e|e
    · rw [e]
      exact q.avoids_point ht p sn (by rw [py];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr dx)).symm) ha hb ab
    rw [mem_singleton.mp e]
    exact q.avoids_point ht b tn (by rw [bz];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr dx)).symm) ha hb ab
  refine ⟨sub_ne_zero.mp (pv ▸ hn),sub_ne_zero.mp (br ▸ ln),?_⟩
  by_contra! h
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1<G.rows.card by omega)
  exact jk (q.inj ht stable hj hk (part.fixed (by rw [card_pair st];omega) j hj k hk))

#print axioms fixed.two_seen
end Torus.Five.Profile.Cluster
