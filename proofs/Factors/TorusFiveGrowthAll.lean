import TorusFiveFixedBound

/-! The growth in one new prime depends only on the number of old prime divisors. -/
namespace Torus.Extension
open Finset
variable {m p q : ℕ}

noncomputable def scale (m : ℕ) := (∏ q ∈ m.primeFactors, q ^ component m q) * fixedBound m

theorem component_pos (mem : q ∈ m.primeFactors) : 1 ≤ component m q := by
  obtain ⟨hq,dq,mz⟩ := Nat.mem_primeFactors.mp mem
  have ha := hq.factorization_pos_of_dvd mz dq
  have hp := Nat.one_lt_pow ha.ne' hq.one_lt
  have full := (power_full_iff hq ha).mpr (le_refl (component m q))
  have floor := full_lower hq ha full
  change floorExp q (m.factorization q) ≤ component m q at floor
  unfold floorExp at floor
  split at floor <;> omega

theorem lo_growth (p m : ℕ) :
    p^(2 + m.primeFactors.card) ≤ lo m p := by
  rw [lo,pow_add,← prod_const]
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod
  intro q hq
  have prime := (Nat.mem_primeFactors.mp hq).1
  have one := component_pos hq
  exact (show p ≤ p+1 by omega).trans ((Nat.le_pow_clog prime.one_lt (p+1)).trans
    (Nat.pow_le_pow_right prime.pos (by omega)))

theorem hi_growth (hp : p.Prime) (m : ℕ) :
    lo m p * fixedBound m ≤ p^(2 + m.primeFactors.card) * scale m := by
  rw [lo,scale,pow_add,← mul_assoc,← prod_const,mul_assoc (p^2) _ (∏ q ∈ m.primeFactors, q ^ component m q),
    ← prod_mul_distrib]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Finset.prod_le_prod
  intro q _
  have lt := Nat.pow_pred_clog_lt_self q (show 1 < p+1 by have := hp.pos;omega)
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ lt)

theorem growth (hm : 0 < m) (hp : p.Prime) (large : 2*m < p)
    (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    p^(2 + m.primeFactors.card) ≤ exactFormula (m*p) ∧
    exactFormula (m*p) ≤ p^(2 + m.primeFactors.card) * scale m := by
  obtain ⟨loDiv,hiDiv⟩ := sandwich hm hp large range
  have pos := (formula_period _ (hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hm))).1.1.1
  have h : fixedBound m ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ h => pow_ne_zero _ (Nat.mem_primeFactors.mp h).1.ne_zero
  have pos' : 0 < lo m p := (Nat.pow_pos hp.pos).trans_le (lo_growth p m)
  exact ⟨(lo_growth p m).trans (Nat.le_of_dvd pos loDiv),
    (Nat.le_of_dvd (Nat.mul_pos pos' (Nat.pos_of_ne_zero h))
      (hiDiv.trans (bound_factor m hp))).trans (hi_growth hp m)⟩

theorem growth_all (hm : 0 < m) (hp : p.Prime) (large : 12*m + 4 ≤ p) :
    p^(2 + m.primeFactors.card) ≤ exactFormula (m*p) ∧
    exactFormula (m*p) ≤ p^(2 + m.primeFactors.card) * scale m := by
  apply growth hm hp (by omega)
  intro q hq
  have := Nat.le_of_dvd hm (Nat.mem_primeFactors.mp hq).2.1
  exact Or.inr (by omega)

#print axioms growth_all
end Torus.Extension
