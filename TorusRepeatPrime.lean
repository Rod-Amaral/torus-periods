import TorusRepeatThreshold

/-! Exact least periods for one prime power and a sufficiently large second prime. -/
namespace Torus.Repeat
variable {q a p k : ℕ}

theorem amplify (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) (large : 2*q^a < p) :
    Amplifies p q a k ↔
      (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1) ≤ k := by
  let _ : Fact q.Prime := ⟨hq⟩
  have lt : q < p := by have := Nat.le_self_pow ha.ne' q; omega
  have odd := hq.two_le.trans_lt lt
  have co := (Nat.coprime_primes hq hp).mpr lt.ne
  have pp : period p = p^2 := by
    have h : ordCompl[p] p = 1 := by rw [hp.factorization_self,pow_one,Nat.div_self hp.pos]
    rw [period,hp.primeFactors,Finset.prod_singleton,threshold,h,mul_one,
      Nat.clog_eq_one le_rfl hp.two_le,cost,hp.factorization_self,ite_eq_right odd.ne']
  have pe := plane p hp odd
  constructor
  · intro H
    have hpdiv : p ∈ (period p).divisors := by
      rw [pp]
      exact Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by decide),pow_ne_zero _ hp.ne_zero⟩
    have hh := H p hpdiv
    rw [pe,Nat.mul_comm p (q^a),Nat.mul_comm p (q^k)] at hh
    exact (sharp hq ha hp range k).mp hh
  intro H s hs
  have full : tau (q^a) (q^k) = 2*q^a := (power_full_iff hq ha).mpr (by omega)
  rw [pp] at hs
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hs).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [pow_zero]
    have h := Transfer.product p 1 a k 0 ha hp.pos Nat.one_pos
      (by simpa using co.symm) (by rw [one_column hp.pos,pow_one]; exact hq.two_le) full
    exact h
  · rw [pow_one,pe,Nat.mul_comm p (q^a),Nat.mul_comm p (q^k)]
    exact (sharp hq ha hp range k).mpr H
  · have h := stabilize (q^a) (q^k) p 1 2 1 hp Nat.one_pos (Nat.pow_pos hq.pos)
      (Nat.pow_pos hq.pos) ((co.pow_left a).mul_left (co.pow_left k))
      (by simpa using large.le) (by rw [cost,ite_eq_right odd.ne'])
    have h' := stabilize 1 1 p 1 2 1 hp Nat.one_pos Nat.one_pos Nat.one_pos (by simp)
      (by simpa using hp.two_le) (by rw [cost,ite_eq_right odd.ne'])
    rw [pow_one,one_mul,one_mul,one_column Nat.one_pos] at h'
    rw [pow_one,full] at h
    rw [Nat.mul_comm p (q^a),Nat.mul_comm (p^2) (q^k),h,h']
    ring

theorem formula (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) (large : 2*q^a < p) :
    exactFormula (q^a*p) = exactFormula (q^a) * q^(Nat.clog q (p+1)-1) * p^2 := by
  have lt : q < p := by have := Nat.le_self_pow ha.ne' q; omega
  have co := (Nat.coprime_primes hq hp).mpr lt.ne
  have pos := Nat.pow_pos hq.pos (n:=a)
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right (q^a) hp.pos)
  have factors : (q^a*p).primeFactors = {q,p} := by
    rw [Nat.primeFactors_mul pos.ne' hp.ne_zero,Nat.primeFactors_prime_pow ha.ne' hq,hp.primeFactors]
    simp
  have mem : q ∈ (q^a*p).primeFactors := by rw [factors]; simp
  obtain ⟨h,least⟩ := formula_period _ hm
  have exp : (q^a*p).factorization p = 1 := by
    rw [Nat.factorization_mul pos.ne' hp.ne_zero,add_apply,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (co.pow_left a).symm)]
  have compl : ordCompl[p] (q^a*p) = q^a := by rw [exp,pow_one,Nat.mul_div_cancel _ hp.pos]
  have ep := prime_exponent (hq.two_le.trans_lt lt) exp (by rw [compl];exact large.le) (Nat.mul_pos pos hp.pos)
  have iff (j : ℕ) : (exactFormula (q^a*p)).factorization q ≤ j ↔
      (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1) ≤ j := by
    rw [← amplify hq ha hp range large]
    exact (amplification_iff hq hp.pos ha co.symm (by rwa [Nat.mul_comm])
      (show IsPeriod (p*q^a) (exactFormula (q^a*p)) by rw [Nat.mul_comm p]; exact h.1)
      (by rw [Nat.mul_comm p]; exact least)).symm
  have eq := le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)
  have base : exactFormula (q^a) = q^(exactFormula (q^a)).factorization q := by
    rw [exactFormula,Nat.primeFactors_prime_pow ha.ne' hq,Finset.prod_singleton,Nat.factorization_pow_self hq]
  conv => lhs; rw [exactFormula,factors,Finset.prod_pair lt.ne,ep,exponent_eq hm h.1 least mem,eq,pow_add]
  rw [← base]

theorem period_iff (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) (large : 2*q^a < p) (M : ℕ) :
    SetPeriod (q^a*p) M ↔ 0 < M ∧ (exactFormula (q^a) * q^(Nat.clog q (p+1)-1) * p^2) ∣ M := by
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right (q^a) hp.pos)
  rw [period_iff_formula_dvd hm, formula hq ha hp range large]

/-- The lower estimate for q needs no size comparison between p and q^a. -/
theorem lower (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) :
    (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1) ≤
      (exactFormula (q^a*p)).factorization q := by
  have lt : q < p := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) q
    omega
  have co := (Nat.coprime_primes hp hq).mpr lt.ne'
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right (q^a) hp.pos)
  obtain ⟨h,least⟩ := formula_period _ hm
  let k := (exactFormula (q^a*p)).factorization q
  have amp : Amplifies p q a k := (amplification_iff hq hp.pos ha co (by rwa [Nat.mul_comm])
    (show IsPeriod (p*q^a) (exactFormula (q^a*p)) by rw [Nat.mul_comm p]; exact h.1)
    (by rw [Nat.mul_comm p]; exact least)).mpr le_rfl
  have pp : period p = p^2 := by
    have h : ordCompl[p] p = 1 := by rw [hp.factorization_self,pow_one,Nat.div_self hp.pos]
    rw [period,hp.primeFactors,Finset.prod_singleton,threshold,h,mul_one,
      Nat.clog_eq_one le_rfl hp.two_le,cost,hp.factorization_self,ite_eq_right (hq.two_le.trans_lt lt).ne']
  have hpdiv : p ∈ (period p).divisors := by
    rw [pp]
    exact Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by decide),pow_ne_zero _ hp.ne_zero⟩
  have hh := amp p hpdiv
  rw [plane p hp (hq.two_le.trans_lt lt),Nat.mul_comm p (q^a),Nat.mul_comm p (q^k)] at hh
  exact (sharp hq ha hp range k).mp hh

#print axioms lower
#print axioms amplify
#print axioms formula
#print axioms period_iff
end Torus.Repeat
