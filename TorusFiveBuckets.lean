import TorusFiveRules

/-! A group of five rows of size at least two needs at least three buckets.
    When two such groups are compared, every row must have a different bucket. -/
namespace Torus.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def bins (f : K → K) := univ.image f

theorem many_bins {f : K → K} (small : ∀ a, (univ.filter fun i => f i = a).card ≤ 2) :
    3 ≤ (bins f).card := by
  have maps : Set.MapsTo f (univ : Finset K) (bins f) :=
    fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  have h := (card_eq_sum_card_fiberwise maps).le.trans
    (sum_le_card_nsmul (bins f) _ 2 (fun a _ => small a))
  rw [card_univ,ZMod.card,smul_eq_mul] at h
  omega

theorem small_bins {f : K → K} {n : K → ℕ} (heavy : ∀ i, 2 ≤ n i)
    (bound : ∀ a, ∑ i ∈ univ.filter (fun i => f i = a), n i ≤ 5) :
    ∀ a, (univ.filter fun i => f i = a).card ≤ 2 := by
  intro a
  let S := univ.filter fun i => f i = a
  have le : ∑ _ ∈ S, 2 ≤ 5 := (sum_le_sum (fun i _ => heavy i)).trans (bound a)
  rw [sum_const,smul_eq_mul] at le
  change S.card ≤ 2
  omega

theorem no_collision {A B D : Finset K} (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (hd : 3 ≤ D.card) {x y : K} (ne : x ≠ y)
    (h : ∀ v ∈ D, ∀ a ∈ A, ∀ b ∈ B, a-v*x ≠ b-v*y) : False := by
  let W := D.image (fun v => v*(y-x))
  have card : W.card = D.card := card_image_of_injective D
    (fun _ _ h => mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) h)
  have ex (t : K) (ht : t ∈ W) (a : K) (ha : a ∈ A) (b : K) (hb : b ∈ B) :
      a+t ≠ b := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    intro eq
    exact h v hv a ha b hb (by linear_combination eq)
  have := translate A B W (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (card_pos.mp (by omega)) ex
  omega

theorem permutation {f g : K → K} {n : K → ℕ} {A : Plane} {v : K → K}
    (heavy : ∀ i, 2 ≤ n i) (thick : ∀ i, 2 ≤ (A i).card)
    (bound : ∀ a, ∑ i ∈ univ.filter (fun i => g i = a), n i ≤ 5)
    (inj : Function.Injective v)
    (disjoint : ∀ x y, x ≠ y → f x = f y →
      ∀ j, ∀ a ∈ A x, ∀ b ∈ A y, a-v (g j)*x ≠ b-v (g j)*y) :
    Function.Bijective f := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  by_contra ne
  have size : 3 ≤ ((bins g).image v).card := by
    rw [card_image_of_injective _ inj]
    exact many_bins (small_bins heavy bound)
  apply no_collision (thick x) (thick y) size ne
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact disjoint x y ne he j

#print axioms permutation
end Torus.Five
