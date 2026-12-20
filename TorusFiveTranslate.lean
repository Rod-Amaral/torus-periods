import TorusFiveSlopes

/-! A short translation count for three nonempty sets in the five-element field. -/
namespace Torus.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {A B D : Finset K}

def Avoid (A B D : Finset K) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ D, a+b+d ≠ 0

theorem Avoid.swap (h : Avoid A B D) : Avoid B A D :=
  fun a ha b hb d hd => by rw [add_comm a b]; exact h _ hb _ ha _ hd

theorem Avoid.rotate (h : Avoid A B D) : Avoid D A B :=
  fun d hd a ha b hb => by rw [add_assoc,add_comm d]; exact h _ ha _ hb _ hd

theorem pair_bound (h : Avoid A B D) {d : K} (hd : d ∈ D) :
    A.card + B.card ≤ 5 ∧
    (A.card + B.card = 5 → (∑ a ∈ A, a) - (∑ b ∈ B, b) - B.card*d = 0) := by
  let T := B.image fun b => -b-d
  have dis : Disjoint A T := by
    refine disjoint_left.mpr ?_
    intro a ha ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact h _ ha _ hb d hd (by ring)
  have inj : Function.Injective (fun b : K => -b-d) := by
    intro b c e
    simpa using e
  have sz : (A ∪ T).card = A.card + B.card := by
    rw [card_union_of_disjoint dis]
    exact congrArg (A.card + ·) (card_image_of_injective B inj)
  have five : (univ : Finset K).card = 5 := by rw [card_univ,ZMod.card]
  constructor
  · rw [← sz]
    exact (card_le_card (subset_univ _)).trans five.le
  intro eq
  have all := eq_of_subset_of_card_le (subset_univ (A ∪ T)) (by rw [five,sz,eq])
  have sum : (∑ a ∈ A ∪ T, a) = 0 := by
    rw [all,expand]
    decide +kernel
  rw [sum_union dis] at sum
  unfold T at sum
  rw [sum_image inj.injOn,sum_sub_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul] at sum
  linear_combination sum

theorem strict_pair (h : Avoid A B D) (a : 0 < A.card) (b : 0 < B.card)
    (many : 2 ≤ D.card) : A.card + B.card ≤ 4 := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
  obtain ⟨le,u⟩ := pair_bound h hx
  by_contra! big
  have eq : A.card + B.card = 5 := by omega
  have lo : (B.card : K) ≠ 0 := fun h =>
    (by omega : B.card < 5).not_ge (Nat.le_of_dvd b ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have v := (pair_bound h hy).2 eq
  have m : (B.card : K)*(x-y) = 0 := by linear_combination v - u eq
  exact mul_ne_zero lo (sub_ne_zero.mpr ne) m

theorem three_bound (h : Avoid A B D) (a : 0 < A.card) (b : 0 < B.card)
    (d : 0 < D.card) : A.card+B.card+D.card ≤ 6 := by
  obtain ⟨x,hx⟩ := card_pos.mp a
  obtain ⟨y,hy⟩ := card_pos.mp b
  obtain ⟨z,hz⟩ := card_pos.mp d
  have ab := (pair_bound h hz).1
  have da := (pair_bound h.rotate hy).1
  have bd := (pair_bound h.rotate.rotate hx).1
  by_cases ha : A.card ≤ 1
  · omega
  by_cases hb : B.card ≤ 1
  · omega
  by_cases hd : D.card ≤ 1
  · omega
  have u := strict_pair h a b (by omega)
  have v := strict_pair h.rotate d a (by omega)
  have w := strict_pair h.rotate.rotate b d (by omega)
  omega

theorem translate (A B D : Finset K) (a : A.Nonempty) (b : B.Nonempty) (d : D.Nonempty)
    (separate : ∀ t ∈ D, ∀ x ∈ A, ∀ y ∈ B, x+t ≠ y) : A.card+B.card+D.card ≤ 6 := by
  let C := B.image (fun y => -y)
  have eq : C.card = B.card := card_image_of_injective B neg_injective
  have ok : Avoid A C D := by
    intro x hx z hz t ht e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact separate t ht x hx y hy (by linear_combination e)
  rw [← eq]
  exact three_bound ok (card_pos.mpr a) (by rw [eq]; exact card_pos.mpr b) (card_pos.mpr d)

#print axioms translate
end Torus.Five
