import TorusSquares

/-! Simultaneous lower divisor for all widths and exact exponents for
large prime-square factors. -/
namespace Torus

variable {m M p : ℕ}

def doublePrimes (m : ℕ) := m.primeFactors.filter fun p => 2 < p ∧ m.factorization p = 2

theorem stronger_divisor (hm : 1 < m) (h : SetPeriod m M) :
    m^2 * (∏ p ∈ doublePrimes m, p) ∣ 2*M := by
  have div := period_square hm h
  have pos : 0 < 2*M := Nat.mul_pos (by decide) ((setPeriod_iff hm).mp h).1
  have qpos := Nat.div_pos (Nat.le_of_dvd pos div) (Nat.pow_pos (show 0 < m by omega))
  nth_rw 1 [← Nat.mul_div_cancel' div]
  apply mul_dvd_mul_left
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.prime
  · intro p hpm
    obtain ⟨hpm',ho,he⟩ := Finset.mem_filter.mp hpm
    have hp := (Nat.mem_primeFactors.mp hpm').1
    have lo := (hp.pow_dvd_iff_le_factorization pos.ne').mp
      (dvd_mul_of_dvd_right (square_factor_dvd hm hp ho he h) 2)
    have h1 : p^1 ∣ 2*M/m^2 := by
      apply (hp.pow_dvd_iff_le_factorization qpos.ne').mpr
      rw [Nat.factorization_div div,Finsupp.tsub_apply,Nat.factorization_pow,
        smul_apply,smul_eq_mul,he]
      omega
    rwa [pow_one] at h1

theorem square_exponent (hm : 1 < m) (hp : p.Prime) (ho : 2 < p)
    (he : m.factorization p = 2) (big : 2 * ordCompl[p] m ≤ p) :
    (exactFormula m).factorization p = 5 := by
  obtain ⟨h,least⟩ := formula_period _ hm
  have hn : m ≠ 0 := by omega
  have hr := Nat.ordCompl_pos p hn
  have ha : 0 < m.factorization p := by omega
  have co := (Nat.coprime_ordCompl hp hn).symm
  have de : ordCompl[p] m * ordProj[p] m = m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  apply le_antisymm
  · have hi := (amplification_iff hp hr ha co (by rwa [de])
      (show IsPeriod _ (exactFormula m) by rw [de]; exact h.1)
      (by rw [de]; exact least)).mp (amplifies_ceiling hp hr ha co)
    rw [Nat.clog_eq_one (Nat.le_mul_of_pos_right _ hr) big,cost,he,ite_eq_right ho.ne'] at hi
    exact hi
  · exact (hp.pow_dvd_iff_le_factorization h.1.1.ne').mp
      (square_factor_dvd hm hp ho he ((setPeriod_iff hm).mpr h.1))

#print axioms stronger_divisor
#print axioms square_exponent
end Torus
