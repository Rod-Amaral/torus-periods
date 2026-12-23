import TorusFiveUniversalTest
import TorusFiveBigProduct
namespace Torus.Ovals
open Extension
variable {m n p q r s a b T : ℕ}

def Detects (m p T : ℕ) :=
  ∀ n : ℕ, 0<n → p.Coprime n → tau (m*p) (n*p) = tau (m*p) (n.gcd T*p)

theorem residual (hp : p.Prime) (hq : q.Prime) (hr : 0<r)
    (cop : p.Coprime r) (coq : q.Coprime r) (a k : ℕ) :
    tau (r*q^a*p) (q^k*p) = tau (q^a*p) (q^k*p) := by
  have pos := Nat.mul_pos (Nat.pow_pos hq.pos (n:=a)) hp.pos
  have pos' := Nat.mul_pos (Nat.pow_pos hq.pos (n:=k)) hp.pos
  rw [mul_assoc, mul_comm r,transpose_tau (Nat.mul_pos pos hr) pos',
    strip _ _ r pos' pos hr (((coq.pow_left k).mul_left cop).mul_left ((coq.pow_left a).mul_left cop)),
    transpose_tau pos' pos]

theorem Detects.component_bound (h : Detects m p T) (hp : p.Prime) (ht : 0<T)
    (cp : p.Coprime m) (mem : q∈m.primeFactors) (range : Linear.Range q p) :
    component m q + (Nat.clog q (p+1)-1) ≤ T.factorization q := by
  obtain ⟨hq,dq,mz⟩ := Nat.mem_primeFactors.mp mem
  have ha := hq.factorization_pos_of_dvd mz dq
  have hr := Nat.ordCompl_pos q mz
  have cr := cp.of_dvd_right (Nat.ordCompl_dvd m q)
  have cq := cp.of_dvd_right dq
  have qr := Nat.coprime_ordCompl hq mz
  let k := component m q + (Nat.clog q (p+1)-1)
  have eq := h (q^k) (Nat.pow_pos hq.pos) (cq.pow_right k)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_left (q^k) T)
  have le : j ≤ T.factorization q := (hq.pow_dvd_iff_le_factorization ht.ne').mp
    (hj ▸ Nat.gcd_dvd_right (q^k) T)
  have prod : ordCompl[q] m * ordProj[q] m = m := Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have strip' (d : ℕ) : tau (m*p) (q^d*p) = tau (ordProj[q] m*p) (q^d*p) := by
    have e := residual hp hq hr cr qr (m.factorization q) d
    rwa [prod] at e
  rw [hj,strip',strip'] at eq
  have full := (Linear.sharp hq ha hp range k).mpr le_rfl
  exact ((Linear.sharp hq ha hp range j).mp (eq.symm.trans full)).trans le

theorem Detects.base (h : Detects m p T) (hm : 1<m) (hp : p.Prime) (ht : 0<T)
    (large : 2*m<p) (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    SetPeriod m T := by
  refine (period_iff_formula_dvd hm).mpr ⟨ht,?_⟩
  apply (Nat.factorization_le_iff_dvd (formula_period _ hm).1.1.1.ne' ht.ne').mp
  intro q
  by_cases mem : q∈m.primeFactors
  · have cp := Nat.coprime_of_lt_prime (by omega : m≠0) (by omega) hp
    have le : ordCompl[q] m ≤ m := Nat.le_of_dvd (by omega) (Nat.ordCompl_dvd m q)
    have log := Nat.clog_mono_right q (show 2*ordCompl[q] m ≤ p+1 by omega)
    exact (transfer_log hm mem).trans ((Nat.add_le_add_left (Nat.sub_le_sub_right log 1) _).trans
      (h.component_bound hp ht cp mem (range q mem)))
  by_cases prime : q.Prime
  · have nd : ¬ q∣exactFormula m := by
      intro d
      have per := (formula_period _ hm).2 (period m) ⟨period_pos _,fun n hn => periodic _ n hm hn⟩
      exact mem (Nat.mem_primeFactors.mpr ⟨prime,prime_of_period prime (d.trans per),by omega⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ prime]
  exact Nat.zero_le _

#print axioms Detects.component_bound
#print axioms Detects.base
end Torus.Ovals
