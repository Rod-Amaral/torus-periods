import TorusTransferProduct

/-!
Comparison between the p-adic exponents of the least periods
at a width and at its full p-primary component.
-/
namespace Torus

variable {p a b k m r : ℕ}

theorem power_full_iff (hp : p.Prime) (ha : 0 < a) :
    tau (p^a) (p^b) = 2*p^a ↔ (exactFormula (p^a)).factorization p ≤ b := by
  have hm := Nat.one_lt_pow ha.ne' hp.one_lt
  obtain ⟨hl,least⟩ := formula_period _ hm
  have h := amplification_iff (b:=b) hp Nat.one_pos ha (Nat.coprime_one_left p)
    (by rwa [one_mul]) (by rw [one_mul]; exact hl.1 : IsPeriod _ (exactFormula (p^a)))
    (by rw [one_mul]; exact least)
  rw [← h]
  constructor
  · intro full s hs
    have d := (Nat.mem_divisors.mp hs).1
    rw [show period 1 = 1 by simp [period]] at d
    rw [Nat.eq_one_of_dvd_one d,one_mul,one_mul,one_column Nat.one_pos,full,Nat.mul_comm]
  · intro h
    have hh := h 1 (Nat.one_mem_divisors.mpr (period_pos _).ne')
    rwa [one_mul,one_mul,one_column Nat.one_pos,Nat.mul_comm _ 2] at hh

theorem transfer_amplifies (hp : p.Prime) (ha : 0 < a) (hr : 0 < r) (co : r.Coprime p)
    (hk : 2*r ≤ p^(k+1)) (full : tau (p^a) (p^b) = 2*p^a) :
    Amplifies r p a (b+k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro s hd
  exact Transfer.product r s a b k ha hr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos r))
    (divisor_coprime hp co hd) ((tau_bound r s).trans hk) full

theorem transfer_bounds (hm : 1 < m) (hpm : p ∈ m.primeFactors)
    (hk : 2*ordCompl[p] m ≤ p^(k+1)) :
    (exactFormula (ordProj[p] m)).factorization p ≤ (exactFormula m).factorization p ∧
    (exactFormula m).factorization p ≤ (exactFormula (ordProj[p] m)).factorization p + k := by
  obtain ⟨hp,hd,hm0⟩ := Nat.mem_primeFactors.mp hpm
  have hr := Nat.ordCompl_pos p hm0
  have ha := hp.factorization_pos_of_dvd hm0 hd
  have co := (Nat.coprime_ordCompl hp hm0).symm
  have de : ordCompl[p] m * ordProj[p] m = m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  obtain ⟨h,least⟩ := formula_period _ hm
  constructor
  · exact (power_full_iff hp ha).mp (full_component hm h.1 hpm)
  · apply (amplification_iff hp hr ha co (by rwa [de])
      (show IsPeriod _ (exactFormula m) by rw [de]; exact h.1)
      (by rw [de]; exact least)).mp
    exact transfer_amplifies hp ha hr co hk ((power_full_iff hp ha).mpr le_rfl)

theorem transfer_power (hm : 1 < m) (hpm : p ∈ m.primeFactors)
    (big : 2*ordCompl[p] m ≤ p) :
    (exactFormula m).factorization p = (exactFormula (ordProj[p] m)).factorization p := by
  obtain ⟨lo,hi⟩ := transfer_bounds (k:=0) hm hpm (by simpa using big)
  exact le_antisymm hi lo

theorem transfer_log (hm : 1 < m) (hpm : p ∈ m.primeFactors) :
    (exactFormula m).factorization p ≤
      (exactFormula (ordProj[p] m)).factorization p + (Nat.clog p (2*ordCompl[p] m)-1) := by
  obtain ⟨hp,_,hm0⟩ := Nat.mem_primeFactors.mp hpm
  apply (transfer_bounds hm hpm ?_).2
  exact (Nat.le_pow_clog hp.one_lt _).trans (Nat.pow_le_pow_right hp.pos (by omega))

theorem component_period_dvd (hm : 1 < m) (hpm : p ∈ m.primeFactors) :
    exactFormula (ordProj[p] m) ∣ exactFormula m := by
  obtain ⟨hp,hd,hm0⟩ := Nat.mem_primeFactors.mp hpm
  have ha := hp.factorization_pos_of_dvd hm0 hd
  have lo := (power_full_iff hp ha).mp (full_component hm (formula_period _ hm).1.1 hpm)
  have form : exactFormula (ordProj[p] m) = p ^ exponent (ordProj[p] m) p := by
    rw [exactFormula,Nat.primeFactors_prime_pow ha.ne' hp,Finset.prod_singleton]
  rw [form,Nat.factorization_pow_self hp] at lo
  rw [form]
  exact (hp.pow_dvd_iff_le_factorization (formula_period _ hm).1.1.1.ne').mpr lo

#print axioms power_full_iff
#print axioms transfer_power
#print axioms transfer_log
#print axioms component_period_dvd
end Torus
