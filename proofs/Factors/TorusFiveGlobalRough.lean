import TorusFiveJointRate
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

theorem rough_dvd (hm:1<m) (base:2*m≤m.minFac^k) (ge:2≤k) :
    period m∣m^(k+1) := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (by omega:m≠0),←Finset.prod_pow]
  unfold period
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨prime,d,nz⟩ := Nat.mem_primeFactors.mp hp
  have e := prime.factorization_pos_of_dvd nz d
  have low := Nat.minFac_le_of_dvd prime.two_le d
  have l : Nat.clog p (2*ordCompl[p] m)≤k :=
    (Nat.clog_le_iff_le_pow prime.one_lt).mpr
      ((Nat.mul_le_mul_left 2 (Nat.ordCompl_le m p)).trans (base.trans (Nat.pow_le_pow_left low k)))
  rw [←pow_mul]
  apply pow_dvd_pow
  have g : 2*(m.factorization p)+k≤ m.factorization p * k+2 := by
    nlinarith
  rw [threshold,cost,Nat.mul_succ]
  split <;> omega

theorem rough_full (hm:1<m) (base:2*m≤m.minFac^k) (ge:2≤k)
    (wide:k+1≤n) :
    HasSet m (m^n) (2*m) := by
  have pos := Nat.pow_pos (by omega:0<m) (n:=n)
  have f := tau_full_of_period_dvd stabilize m (m^n) (by omega) pos
    ((rough_dvd hm base ge).trans (pow_dvd_pow _ wide))
  exact f ▸ (tau_isGreatest hm pos).1

theorem primary (hq:q.Prime) (ha:0<a) (hr:0<r) (cop:Nat.Coprime q r)
    (big:3≤n) (le:rate q r≤n) :
    HasSet (q^a*r) ((q^a*r)^n) (2*(q^a*r)) := by
  have pos := Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hq.pos (n:=a)) hr) (n:=n)
  have first : q^(3*a-1)∣(q^a*r)^n := by
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ ((Nat.sub_le _ _).trans
      ((Nat.mul_comm 3 a).le.trans (Nat.mul_le_mul_left _ big)))) _
  rcases hq.two_le.eq_or_lt with e|odd
  · subst q
    have d : shortBudget r ∣ (2^a*r)^n := by
      rw [mul_pow]
      unfold shortBudget
      apply dvd_mul_of_dvd_right
      apply pow_dvd_pow
      unfold rate at le
      rw [show Nat.clog 2 2=1 by decide] at le
      omega
    exact (short_threshold ha hr cop pos d).mpr ((pow_dvd_pow _ (by omega : 2*a-1≤3*a-1)).trans first)
  apply all_odd hq odd ha hr cop pos first
  rw [mul_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ le) _

#print axioms rough_full
#print axioms primary
end Torus.PairCode
