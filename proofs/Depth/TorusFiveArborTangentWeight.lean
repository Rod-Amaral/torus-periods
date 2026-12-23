import TorusFiveArborTangentGradient
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section

section Weight
variable {ι : Type} {κ : Type} [DecidableEq κ] (D : Finset ι) (g : ι → κ)

def weight (D : Finset ι) (g : ι → κ) (b : κ) : ℚ :=
  ↑(#(D.filter (fun x => g x = b)))

theorem weight_sum {S : Finset κ} (L : ∀ x ∈ D, g x ∈ S) :
    ∑ y ∈ S, weight D g y = D.card := by
  unfold weight
  rw [←Nat.cast_sum, ←card_eq_sum_card_fiberwise L]

theorem weight_total [Fintype κ] : ∑ y, weight D g y = D.card :=
  weight_sum D g (fun _ _ => mem_univ _)

theorem weight_sq [Fintype κ] :
    ∑ y, (weight D g y)^2 = ∑ u ∈ D, ∑ v ∈ D, if g v = g u then (1:ℚ) else 0 := by
  rw [← sum_fiberwise D g]
  apply sum_congr rfl
  intro b _
  rw [sq]
  have E (u) (U : u ∈ D.filter (fun x => g x = b)) :
      (∑ v ∈ D, if g v = g u then (1:ℚ) else 0) = weight D g b := by
    rw [(mem_filter.mp U).2,← sum_filter]
    simp [weight]
  rw [sum_congr rfl E,sum_const,nsmul_eq_mul]
  rfl

theorem weight_cs [Fintype κ] {S : Finset κ} (L : ∀ x ∈ D, g x ∈ S) :
    (D.card:ℚ)^2 ≤ S.card * ∑ y, (weight D g y)^2 := by
  have K : (∑ y ∈ S, weight D g y)^2 ≤ (S.card:ℚ) * ∑ y ∈ S, (weight D g y)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) (weight D g)
  rw [weight_sum D g L] at K
  exact K.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity))

end Weight

def slopes (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.erase 0
def bias (r : F) (z : F × F) := z.2 - r*z.1

theorem slopes_count (p : ℕ) [Fact p.Prime] : (#(slopes p):ℚ) = (p:ℚ)-1 := by
  rw [slopes,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_sub (prime p).one_le,
    Nat.cast_one]

theorem pair_cost (u v : F × F) :
    (∑ r ∈ slopes p, if bias r v = bias r u then (1:ℚ) else 0) +
      (if v.1 = u.1 then 1 else 0) + (if v.2 = u.2 then 1 else 0) =
      1 + (if v = u then (p:ℚ) else 0) := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨z,w⟩
  by_cases X : z=x
  · subst z
    by_cases Y : w=y
    · subst w
      simp only [↓reduceIte,sum_const,nsmul_eq_mul,mul_one,slopes_count]
      ring
    simp [bias,Y]
  have E (r : F) : bias r (z,w) = bias r (x,y) ↔ r=(w-y)/(z-x) := by
    rw [eq_div_iff (sub_ne_zero.mpr X)]
    simp only [bias]
    constructor <;> intro H <;> linear_combination -H
  simp only [E,sum_ite_eq',slopes,mem_erase,mem_univ,and_true,X,Prod.mk.injEq,
    false_and,ite_false]
  by_cases Y : w=y
  · simp [Y]
  simp [Y,div_ne_zero (sub_ne_zero.mpr Y) (sub_ne_zero.mpr X)]

end
end Torus.Chain.Canopy.Tangent
