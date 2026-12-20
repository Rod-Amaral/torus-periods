import TorusFiveGrowth
import TorusFivePrimeCubes

/-! How the least period changes from one prime-power width to the next. -/
namespace Torus
open Torus.Pencil
variable {p a : ℕ}

theorem power_index (hp : p.Prime) (ha : 0 < a) :
    exactFormula (p^a) = p^(heightIndex p a) := by
  rw [heightIndex,exactFormula,Nat.primeFactors_prime_pow ha.ne' hp,
    Finset.prod_singleton,Nat.factorization_pow_self hp]

theorem power_step (hp : p.Prime) (ha : 0 < a) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ (if p=2 then 2 else 3) ∧
      exactFormula (p^(a+1)) = exactFormula (p^a) * p^d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have grow := index_grows p ha
  have upper := index_upper p ha
  unfold Digits.stride at upper
  refine ⟨heightIndex p (a+1)-heightIndex p a,by omega,by omega,?_⟩
  rw [power_index hp (by omega : 0 < a+1),power_index hp ha,← pow_add,
    Nat.add_sub_of_le (by omega)]

theorem power_four_cases (hp : p.Prime) (odd : 2 < p) :
    exactFormula (p^4) = p^9 ∨ exactFormula (p^4) = p^10 ∨
      (p=5 ∧ exactFormula (p^4) = p^11) := by
  obtain ⟨d,h1,h3,eq⟩ := power_step hp (by decide : 0 < 3)
  rw [ite_eq_right odd.ne'] at h3
  rw [formula_all_prime_cubes hp,← pow_add,cubeExponent,ite_eq_right odd.ne'] at eq
  have hm := Nat.one_lt_pow (by decide : 4 ≠ 0) hp.one_lt
  have lo := odd_power_dvd hm hp odd (by rw [Nat.factorization_pow_self hp];decide)
    (all_widths _ hm).1.1
  rw [Nat.factorization_pow_self hp,eq] at lo
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp lo
  change exactFormula (p^4) = _ at eq
  rw [eq]
  by_cases five : p=5
  · rw [ite_eq_left five] at *
    rcases (show 8+d=9 ∨ 8+d=10 ∨ 8+d=11 by omega) with x|x|x
    · exact Or.inl (by rw [x])
    · exact Or.inr (Or.inl (by rw [x]))
    exact Or.inr (Or.inr ⟨five,by rw [x]⟩)
  rw [ite_eq_right five] at *
  rcases (show 7+d=9 ∨ 7+d=10 by omega) with x|x
  · exact Or.inl (by rw [x])
  exact Or.inr (Or.inl (by rw [x]))

#print axioms power_step
#print axioms power_four_cases
end Torus
