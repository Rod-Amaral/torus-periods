import TorusFiveBinaryFour

/-! A single incidence obstruction forces one more factor of two. -/
namespace Torus.BinaryCases
variable {p k : ℕ}

theorem need_cap (hp : p.Prime) (ho : 2 < p)
    (periodic : SetPeriod (2*p) (2^k*p^2)) :
    HasCap (2*p) (2^k*p) (2*(p+1)) := by
  have two := Nat.prime_two
  have co := (Nat.coprime_primes two hp).mpr ho.ne
  have hm : 1 < 2*p := by omega
  have le : (2^k*p^2).factorization 2 ≤ k := by
    rw [Nat.factorization_mul (pow_ne_zero _ two.ne_zero) (pow_ne_zero _ hp.ne_zero),
      add_apply,Nat.factorization_pow_self two,
      Nat.factorization_eq_zero_of_not_dvd (two.coprime_iff_not_dvd.mp (co.pow_right 2))]
    omega
  have amp := amplifies_of_period two hp.pos Nat.one_pos co.symm
    (by rw [pow_one,Nat.mul_comm]; exact hm)
    (show IsPeriod (p*2^1) (2^k*p^2) by
      rw [pow_one,Nat.mul_comm p]; exact (setPeriod_iff hm).mp periodic) le
  have pp : period p = p^2 := by
    have h : ordCompl[p] p = 1 := by rw [hp.factorization_self,pow_one,Nat.div_self hp.pos]
    rw [period,hp.primeFactors,Finset.prod_singleton,threshold,h,mul_one,
      Nat.clog_eq_one le_rfl hp.two_le,cost,hp.factorization_self,ite_eq_right ho.ne']
  have hpdiv : p ∈ (period p).divisors := by
    rw [pp]
    exact Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by decide),pow_ne_zero _ hp.ne_zero⟩
  have eq := amp p hpdiv
  rw [plane p hp ho,pow_one,Nat.mul_comm p 2,Nat.mul_comm p (2^k)] at eq
  rw [← eq]
  exact tau_spec (by omega) (Nat.mul_pos (Nat.pow_pos two.pos) hp.pos)

theorem level (hp : p.Prime) (ho : 2 < p)
    (upper : SetPeriod (2*p) (2^(k+1)*p^2))
    (no : ¬ HasCap (2*p) (2^k*p) (2*(p+1))) :
    exactFormula (2*p) = 2^(k+1)*p^2 := by
  have hm : 1 < 2*p := by omega
  have pos := Nat.pow_pos hp.pos (n:=2)
  have dvd := (all_widths _ hm).2 _ upper
  have low : p^2 ∣ exactFormula (2*p) := by
    have dd := period_square hm (all_widths _ hm).1.1
    rw [mul_pow] at dd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      (dvd_trans (mul_dvd_mul_right (by decide : 2 ∣ 2^2) (p^2)) dd)
  obtain ⟨r,er⟩ := low
  rw [er,Nat.mul_comm (2^(k+1))] at dvd ⊢
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_left pos dvd)
  by_cases e : i = k+1
  · rw [e]
  apply False.elim
  apply no
  apply need_cap hp ho
  rw [period_iff_formula_dvd hm,er,Nat.mul_comm (2^k)]
  exact ⟨Nat.mul_pos pos (Nat.pow_pos Nat.prime_two.pos),
    Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))⟩

#print axioms need_cap
#print axioms level
end Torus.BinaryCases
