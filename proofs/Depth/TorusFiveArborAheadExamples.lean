import TorusFiveArborAheadMix
namespace Torus.Near
open ArcGap Ovals Finset Tall Average
variable {q r p m n a b k j l d u v c:ℕ}

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem power390620 : (exactFormula 390620).factorization 5=8:=by
  have P:Nat.Prime 19531:=by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H:∀ i:Fin 140,2 ≤ i.val → ¬ i.val ∣ 19531:=by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h
  have S:Enough (2^2) 2 19531 2:=by
    intro i hi
    interval_cases i <;> decide
  have Qp:Nat.Prime 5:=by decide
  have H:=power_mix (q:=5) (a:=1) (r:=2) (c:=2) (p:=19531) (k:=6) (u:=19531) (v:=1) (d:=2)
    Qp (by decide) P (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))
    (by decide) (by decide) S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [pow_one 5,formula_odd_prime 5 Qp (by decide),Nat.factorization_pow_self Qp] at H
  exact H

theorem power54441076 : (exactFormula 54441076).factorization 379=3:=by
  have P:Nat.Prime 35911:=by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H:∀ i:Fin 190,2 ≤ i.val → ¬ i.val ∣ 35911:=by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h
  have S:Enough (2^2) 2 35911 6:=by
    intro i hi
    interval_cases i <;> decide
  have Qp:Nat.Prime 379:=by decide
  have H:=power_mix (q:=379) (a:=1) (r:=2) (c:=2) (p:=35911) (k:=1) (u:=35909) (v:=3) (d:=6)
    Qp (by decide) P (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))
    (by decide) (by decide) S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [pow_one 379,formula_odd_prime 379 Qp (by decide),Nat.factorization_pow_self Qp] at H
  exact H

theorem power418195917 : (exactFormula 418195917).factorization 53=5:=by
  have P:Nat.Prime 876721:=by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H:∀ i:Fin 937,2 ≤ i.val → ¬ i.val ∣ 876721:=by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h
  have S:Enough (3^2) 2 876721 16:=by
    intro i hi
    interval_cases i <;> decide
  have Qp:Nat.Prime 53:=by decide
  have H:=power_mix (q:=53) (a:=1) (r:=3) (c:=2) (p:=876721) (k:=3) (u:=876719) (v:=3) (d:=16)
    Qp (by decide) P (by decide) (by decide)
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))
    (by decide) (by decide) S (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [pow_one 53,formula_odd_prime 53 Qp (by decide),Nat.factorization_pow_self Qp] at H
  exact H
end Torus.Near
