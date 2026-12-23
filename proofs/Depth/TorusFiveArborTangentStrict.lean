import TorusFiveArborTangentMoment
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section

theorem scalar {q x r C R T D : ℚ}
    (P : 1 < q) (X : 1 < x) (Y : x < r)
    (col : q*x^2 ≤ C) (row : (q*x)^2 ≤ r*R)
    (mass : D+C+R=(q*x)^2+q*x*q)
    (hit : ((q-1)*(q*x)-T)^2 ≤ ((q-1)*q-T)*(D-T))
    (small : 0 ≤ T) (large : T ≤ (q-1)*q) :
    T*(x-1)*(r-1) < q^2*(r-x) := by
  have P₀ : 0 < q := by linarith
  have R₀ : 0 < r := by linarith
  have X₀ : 0 < x := by linarith
  have V : r*(D-(q-1)*q*x^2) ≤ q^2*x*(r-x) := by
    linarith only [congrArg (fun z => r*z) mass, mul_le_mul_of_nonneg_left col R₀.le,row]
  have W : ((q-1)*q)*T*(x-1)^2 ≤ ((q-1)*q-T)*(D-(q-1)*q*x^2) := by
    linarith only [hit]
  have B : (q-1)*q * T * (r*(x-1)^2+x*(r-x)) ≤
      (q-1)*q * (q^2*x*(r-x)) := by
    have I : 0 ≤ T*q*x*(r-x) := by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr Y.le)
    linarith only [mul_le_mul_of_nonneg_left W R₀.le,
      mul_le_mul_of_nonneg_left V (sub_nonneg.mpr large),I]
  rw [mul_assoc ((q-1)*q)] at B
  have K := le_of_mul_le_mul_left B (mul_pos (sub_pos.mpr P) P₀)
  rcases small.eq_or_lt with E|E
  · rw [←E,zero_mul,zero_mul]
    exact mul_pos (by positivity) (sub_pos.mpr Y)
  apply lt_of_mul_lt_mul_left _ X₀.le
  linarith only [K,mul_pos E (sub_pos.mpr Y)]

def palette (A : Finset (F × F)) := A.image Prod.snd
def mean (A : Finset (F × F)) : ℚ := A.card / (p:ℚ)

theorem mean_eq (A : Finset (F × F)) : (p:ℚ)*mean A=A.card := by
  have Q : 0 < (p:ℚ) := by exact_mod_cast (prime p).pos
  rw [mean,mul_div_cancel₀ _ Q.ne']

theorem strict (X : 1 < mean A) (Y : mean A < (palette A).card) :
    ((singles A).card:ℚ)*(mean A-1)*((palette A).card-1:ℚ) <
    (p:ℚ)^2*((palette A).card-mean A) := by
  apply scalar (C:=∑ x,(columns A x)^2) (R:=∑ y,(rows A y)^2)
    (D:=∑ l ∈ directions p,(size A l)^2) (by exact_mod_cast (prime p).one_lt) X Y
  · have K := weight_cs A Prod.fst (fun x _ => mem_univ _)
    rw [card_univ,ZMod.card,←mean_eq A] at K
    have Q : 0 < (p:ℚ) := by exact_mod_cast (prime p).pos
    rw [mul_pow,sq (p:ℚ),mul_assoc] at K
    exact le_of_mul_le_mul_left K Q
  · rw [mean_eq]
    exact weight_cs A Prod.snd (fun _ L => mem_image_of_mem _ L)
  · rw [mean_eq]
    exact second A
  · rw [mean_eq]
    exact residual A
  · positivity
  · rw [←direction_count]
    exact_mod_cast card_le_card (show singles A ⊆ directions p from filter_subset _ _)

#print axioms strict
end
end Torus.Chain.Canopy.Tangent
