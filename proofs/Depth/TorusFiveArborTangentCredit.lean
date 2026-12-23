import TorusFiveArborTangentStrict
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section

def credit (p : ℕ) (u : ℚ) : ℚ := p/(u-1)

theorem line_bound {q a b : ℚ} (P : 0 ≤ q) (X : 1 < a) (Y : 1 < b) :
    2*(q/(b-1)) - (q/(b-1)^2)*(a-1) ≤ q/(a-1) := by
  have B := sub_pos.mpr X
  have D := sub_pos.mpr Y
  field_simp
  linarith only [mul_nonneg P (sq_nonneg (a-b))]

theorem total_columns (A : Finset (F × F)) : ∑ i, columns A i = (p:ℚ)*mean A := by
  rw [mean_eq]
  exact weight_total A Prod.fst

theorem col_bound (X : ∀ i, 1 < columns A i) (Y : 1 < mean A) :
    (p:ℚ)*credit p (mean A) ≤ ∑ i, credit p (columns A i) := by
  have B := sum_le_sum (s:=univ) (fun i _ =>
    line_bound (q:=(p:ℚ)) (by positivity) (X i) Y)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,sum_sub_distrib,total_columns,
    sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card] at B
  apply le_trans _ B
  have K := sub_pos.mpr Y
  unfold credit
  apply le_of_eq
  field_simp
  ring

theorem select (Z : F → ℕ) (B : (∑ i, Z i) ≤ (singles A).card)
    (X : ∀ i, 1 < columns A i)
    (R : ∀ i, columns A i ≤ (palette A).card)
    (D : ∃ i, columns A i < (palette A).card) :
    ∃ i, columns A i < (palette A).card ∧
        (Z i:ℚ) + credit p (palette A).card < credit p (columns A i) := by
  have P : 0 < (p:ℚ) := by exact_mod_cast (prime p).pos
  have L : 1 < mean A := by
    apply lt_of_mul_lt_mul_left _ P.le
    rw [←total_columns]
    have K := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => X i)
    simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card] using K
  have H : mean A < (palette A).card := by
    apply lt_of_mul_lt_mul_left _ P.le
    rw [←total_columns]
    obtain ⟨i,I⟩ := D
    have K := sum_lt_sum (s:=univ) (fun i _ => R i) ⟨i,mem_univ _,I⟩
    simpa only [sum_const,nsmul_eq_mul,card_univ,ZMod.card] using K
  have W := strict L H
  have K : ((singles A).card:ℚ) + (p:ℚ)*credit p (palette A).card <
      (p:ℚ)*credit p (mean A) := by
    have J := sub_pos.mpr L
    have Y := sub_pos.mpr (L.trans H)
    unfold credit
    field_simp
    linarith only [W]
  by_contra! N
  have E (i : F) : credit p (columns A i) ≤ (Z i:ℚ) + credit p (palette A).card := by
    rcases (R i).eq_or_lt with E|E
    · rw [E]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact N i E
  have I := sum_le_sum (s:=univ) (fun i _ => E i)
  rw [sum_add_distrib,←Nat.cast_sum,sum_const,nsmul_eq_mul,card_univ,ZMod.card] at I
  exact K.not_ge ((col_bound X L).trans (I.trans
    (add_le_add_left (by exact_mod_cast B : ((∑ i,Z i : ℕ):ℚ) ≤ _) _)))

#print axioms select
end
end Torus.Chain.Canopy.Tangent
