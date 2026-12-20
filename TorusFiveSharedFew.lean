import TorusFiveFew

/-! Interpretation of the projection bounds for pairs of common values. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

def few (c : K) := (G.triples c).card ≤ 2 ∧ (G.quads c).card ≤ 1

def deep (c : K) := ∀ i, 2 ≤ G.mass c i

def success (h l : K) := h ≠ l ∧ 11 ≤ G.total h ∧ 8 ≤ G.total l ∧
  (G.few h → G.few l → G.deep h ∧ G.deep l)

theorem marked_row (p : 11 ≤ G.total c) : ∃ i, 3 ≤ G.mass c i := by
  by_contra! h
  have ub : G.total c ≤ ∑ _i : K, 2 :=
    sum_le_sum (fun i _ => Nat.le_of_lt_succ (h i))
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at ub
  omega

end Torus.Five.Profile.Band

namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

theorem source (a : ∀ y, 8 ≤ (P.block y).total h) (x b : K) :
    ∃ s, (P.block x).supplied h b s := by
  obtain ⟨u,eu,hu⟩ := P.has_of_total ((by decide : 0<8).trans_le (a (x+1)))
  have diff : (u.val:K) ≠ x := by rw [eu];simp
  let v := dropDigit (P.Z u) h-rep b
  refine ⟨(v:K)/((u.val:K)-x),u,v,?_,?_,?_⟩
  · simpa only [block,cast_rep] using diff
  · change ((T u).val:ℤ)=(P.a+25*rep h)+125*(rep b+v)
    rw [P.code]
    unfold v
    linear_combination 25*Torus.Five.digits (show (P.Z u:K)=h from hu)
  simp only [block,cast_rep,div_mul_cancel₀ _ (sub_ne_zero.mpr diff)]

theorem shared_few (ht : Valid T) (ne : h ≠ c) (a : ∀ y, 8 ≤ (P.block y).total h)
    (b : ∀ y, 8 ≤ (P.block y).total c) (x : K) : (P.block x).few h :=
  (P.block x).shared_limit ht (P.different ht x h) (P.wide ne.symm b x) (P.source a x)

theorem covered (x h i : K) : (P.block x).mass h i ≤ ((prefixLayer T P.a).group x h i).card := by
  rw [← Band.batch_card]
  apply card_le_card
  intro t ht
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  have E : ((T (index x i k)).val:ℤ)-P.a=25*P.Z (index x i k) := by
    rw [P.code,add_sub_cancel_left]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩,⟨rep k,?_⟩,?_⟩
  · change ((index x i k).val:ℤ)-(rep x+5*rep i)=_
    rw [digits]
    ring
  change (((((T (index x i k)).val:ℤ)-P.a)/25:ℤ):K)=h
  rw [E,Int.mul_ediv_cancel_left _ (by decide : (25:ℤ) ≠ 0)]
  exact (mem_filter.mp hk).2

#print axioms shared_few
end Torus.Five.Profile.Sheet
