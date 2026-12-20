import TorusFiveExclude

/-! No inclined line can join three heavy groups if one has a row of size three. -/
namespace Torus.Five.Core
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Core T) {i l k s t : K}

theorem sec_eq (il : i ≠ l) (li : G.B i = s*i+t) (ll : G.B l = s*l+t) :
    sec G.B i l = s := by
  rw [sec,div_eq_iff (sub_ne_zero.mpr il.symm),li,ll]
  ring

theorem matching (ht : Valid T) (sn : s ≠ 0) (il : i ≠ l)
    (hi : G.heavy i) (hl : G.heavy l) (li : G.B i = s*i+t) (ll : G.B l = s*l+t)
    (r : K) : 2 ≤ ((G.field s t 0 (rep r)).col i).card := by
  have he := G.sec_eq il li ll
  have m := G.cross ht i l hi hl il (Or.inl (he ▸ sn))
  rw [he] at m
  obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp m (r - (G.carry i s t:K))
  change G.C i j-s*j = _ at hj
  refine (hi j).trans (card_le_card (G.include_cell li ?_))
  rw [lane,hj,cast_rep,zero_mul,zero_add]
  ring

theorem trio (ht : Valid T) (sn : s ≠ 0) (il : i ≠ l) (ik : i ≠ k)
    (hi : G.heavy i) (hl : G.heavy l) (hk : G.heavy k)
    (li : G.B i = s*i+t) (ll : G.B l = s*l+t) (lk : G.B k = s*k+t)
    {j : K} (big : 3 ≤ (G.cell i j).card) : l = k := by
  by_contra ne
  let r := G.lane i s t j
  let V := G.field s t 0 (rep r)
  have a : 3 ≤ (V.col i).card := big.trans (card_le_card
    (G.include_cell li (v:=0) (r:=rep r) (by simp [r])))
  have b : 2 ≤ (V.col l).card := G.matching ht sn il.symm hl hi ll li r
  have c : 2 ≤ (V.col k).card := G.matching ht sn ik.symm hk hi lk li r
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (V.col i).card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (V.col l).card)
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have R := V.rules ht (G.regular (Or.inl sn) _ _ _) hx hy
    (fun e => il (ex.symm.trans (e.trans ey)))
  have d : (V.col i).card+(V.col l).card+(V.col k).card ≤ 6 :=
    R.three _ _ _ il ik ne (by exact lt_of_lt_of_le (by decide) a)
      (by exact lt_of_lt_of_le (by decide) b) (by exact lt_of_lt_of_le (by decide) c)
  omega

#print axioms trio
end Torus.Five.Core
