import TorusLinearDigit
import TorusRepeatInduct

/-! A certificate for a period of a prime power times a larger prime. -/
namespace Torus.BinaryCases
variable {q a p k : ℕ}

theorem amplifies_cap (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (large : 2*q^a < p) (full : tau (q^a) (q^k) = 2*q^a)
    (cap : HasCap (q^a*p) (q^k*p) (q^a*(p+1))) : Amplifies p q a k := by
  let _ : Fact q.Prime := ⟨hq⟩
  have lt : q < p := by have := Nat.le_self_pow ha.ne' q; omega
  have odd := hq.two_le.trans_lt lt
  have co := (Nat.coprime_primes hq hp).mpr lt.ne
  have pp : period p = p^2 := by
    have h : ordCompl[p] p = 1 := by rw [hp.factorization_self,pow_one,Nat.div_self hp.pos]
    rw [period,hp.primeFactors,Finset.prod_singleton,threshold,h,mul_one,
      Nat.clog_eq_one le_rfl hp.two_le,cost,hp.factorization_self,ite_eq_right odd.ne']
  have pe := plane p hp odd
  intro s hs
  rw [pp] at hs
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hs).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [pow_zero]
    have h := Transfer.product p 1 a k 0 ha hp.pos Nat.one_pos
      (by simpa using co.symm) (by rw [one_column hp.pos,pow_one]; exact hq.two_le) full
    exact h
  · rw [pow_one,pe,Nat.mul_comm p (q^a),Nat.mul_comm p (q^k)]
    have ub := amplify_bound hq hp.pos hp.pos (co.symm.mul_left co.symm) a k
    rw [pe,Nat.mul_comm p (q^a),Nat.mul_comm p (q^k)] at ub
    exact le_antisymm ub (le_tau (Nat.mul_pos (Nat.pow_pos hq.pos) hp.pos) cap)
  · have h := stabilize (q^a) (q^k) p 1 2 1 hp Nat.one_pos (Nat.pow_pos hq.pos)
      (Nat.pow_pos hq.pos) ((co.pow_left a).mul_left (co.pow_left k))
      (by simpa using large.le) (by rw [cost,ite_eq_right odd.ne'])
    have h' := stabilize 1 1 p 1 2 1 hp Nat.one_pos Nat.one_pos Nat.one_pos (by simp)
      (by simpa using hp.two_le) (by rw [cost,ite_eq_right odd.ne'])
    rw [pow_one,one_mul,one_mul,one_column Nat.one_pos] at h'
    rw [pow_one,full] at h
    rw [Nat.mul_comm p (q^a),Nat.mul_comm (p^2) (q^k),h,h']
    ring

theorem certified (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (large : 2*q^a < p) (full : tau (q^a) (q^k) = 2*q^a)
    (cap : HasCap (q^a*p) (q^k*p) (q^a*(p+1))) : SetPeriod (q^a*p) (q^k*p^2) := by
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
  have le : (exactFormula (q^a*p)).factorization q ≤ k :=
    (amplification_iff hq hp.pos ha co.symm (by rwa [Nat.mul_comm])
      (show IsPeriod (p*q^a) (exactFormula (q^a*p)) by rw [Nat.mul_comm p]; exact h.1)
      (by rw [Nat.mul_comm p]; exact least)).mp (amplifies_cap hq ha hp large full cap)
  rw [period_iff_formula_dvd hm]
  refine ⟨Nat.mul_pos (Nat.pow_pos hq.pos) (Nat.pow_pos hp.pos),?_⟩
  conv => lhs;rw [exactFormula,factors,Finset.prod_pair lt.ne,ep,exponent_eq hm h.1 least mem]
  exact mul_dvd_mul_right (pow_dvd_pow _ le) _

theorem binary (hp : p.Prime) (large : 4 < p) (hk : 0 < k)
    (cap : HasCap (2*p) (2^k*p) (2*(p+1))) : SetPeriod (2*p) (2^k*p^2) := by
  have two : Nat.Prime 2 := by decide
  apply certified two (a:=1) (by decide) hp large _ cap
  rw [power_full_iff two (by decide : 0 < 1),formula_binary 1 (by decide),
    Nat.factorization_pow_self two]
  exact hk

#print axioms certified
#print axioms binary
end Torus.BinaryCases
