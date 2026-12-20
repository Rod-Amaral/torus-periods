import TorusFiveBag

/-! Every occupied third digit sees at least two nonzero exterior directions. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

theorem two_slants (ht : Valid T) (p : P.has x h) :
    2 ≤ ((P.block x).slants h).card := by
  by_contra! hsmall
  have n : ((P.block x).slants h).card ≤ 1 := by omega
  obtain ⟨s,hs⟩ := P.seen ht x h
  have sn := ((P.block x).slant.mp hs).1
  have one (t) (ht : t ∈ (P.block x).slants h) : t=s := card_le_one.mp n _ ht _ hs
  apply P.sparse_line ht p sn one
  intro y yx
  apply P.bag_cap ht
  let V := ((univ : Finset K).erase x).erase y
  have num : 1<V.card := by
    unfold V
    rw [card_erase_of_mem (mem_erase.mpr ⟨yx,mem_univ _⟩),card_erase_of_mem (mem_univ _),
      card_univ,ZMod.card]
    decide
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp num
  have inc (u : K) (m : u ∈ V) :
      s*(u-x)/(u-y) ∈ (P.block y).slants h := by
    obtain ⟨uy,m⟩ := mem_erase.mp m
    have ux := (mem_erase.mp m).1
    obtain ⟨c,ne,hc⟩ := P.changes ht u h
    have e : c-h=s*(u-x) :=
      (div_eq_iff (sub_ne_zero.mpr ux)).mp (one _ (P.see ux hc ne))
    rw [← e]
    exact P.see uy hc ne
  refine one_lt_card.mpr ⟨_,inc z hz,_,inc w hw,?_⟩
  intro e
  have eq := (div_eq_div_iff (sub_ne_zero.mpr (mem_erase.mp hz).1)
    (sub_ne_zero.mpr (mem_erase.mp hw).1)).mp e
  have bad : s*(z-w)*(y-x)=0 := by linear_combination -eq
  exact (mul_ne_zero (mul_ne_zero sn (sub_ne_zero.mpr zw)) (sub_ne_zero.mpr yx)) bad

theorem limit17 (ht : Valid T) (x h : K) : (P.block x).total h ≤ 17 := by
  rw [← P.bag_total]
  by_cases ne : (P.bag x h).Nonempty
  · obtain ⟨v,hv⟩ := ne
    exact P.bag_cap ht (P.two_slants ht ⟨v,P.inside_bag.mp hv⟩)
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  decide

#print axioms two_slants
#print axioms limit17
end Torus.Five.Profile.Sheet
