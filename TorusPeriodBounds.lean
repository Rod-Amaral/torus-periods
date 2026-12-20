import TorusTransfer

/-! A bound on the interaction of distinct prime powers, independent of their individual periods. -/
namespace Torus

variable {m p : ℕ}

def primaryPeriods (m : ℕ) := ∏ p ∈ m.primeFactors, exactFormula (ordProj[p] m)
def interactionBound (m : ℕ) := ∏ p ∈ m.primeFactors, p ^ (Nat.clog p (2*ordCompl[p] m)-1)

theorem primary_formula (hpm : p ∈ m.primeFactors) :
    exactFormula (ordProj[p] m) = p ^ (exactFormula (ordProj[p] m)).factorization p := by
  obtain ⟨hp,hd,hm0⟩ := Nat.mem_primeFactors.mp hpm
  have ha := hp.factorization_pos_of_dvd hm0 hd
  rw [exactFormula,Nat.primeFactors_prime_pow ha.ne' hp,Finset.prod_singleton,
    Nat.factorization_pow_self hp]

theorem period_sandwich (hm : 1 < m) :
    primaryPeriods m ∣ exactFormula m ∧
    exactFormula m ∣ primaryPeriods m * interactionBound m := by
  obtain ⟨h,least⟩ := formula_period _ hm
  constructor
  · unfold primaryPeriods
    conv => rhs; rw [exactFormula]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [primary_formula hp,exponent_eq hm h.1 least hp]
    exact pow_dvd_pow _ ((power_full_iff (Nat.mem_primeFactors.mp hp).1
      ((Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd
        (Nat.mem_primeFactors.mp hp).2.2 (Nat.mem_primeFactors.mp hp).2.1)).mp
      (full_component hm h.1 hp))
  · unfold primaryPeriods interactionBound
    rw [← Finset.prod_mul_distrib]
    conv => lhs; rw [exactFormula]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [primary_formula hp,← pow_add,exponent_eq hm h.1 least hp]
    exact pow_dvd_pow _ (transfer_log hm hp)

#print axioms period_sandwich
end Torus
