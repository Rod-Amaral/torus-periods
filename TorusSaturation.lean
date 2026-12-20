import TorusPeriod

/-!
# Saturation of the bound of two points per row

Delete the prime factors of the width one at a time. The threshold
at any remaining prime can only decrease, so the product lemma applies
at each step. The base case uses the list convention of TorusBase.
-/

namespace Torus

private theorem width_one (n : ℕ) : tau 1 n = 2 := by
  have h : HasCap 1 n 2 := by
    refine ⟨fun _ => (0,0), ?_⟩
    intro i j k hij hik hjk
    omega
  exact le_antisymm (by simpa using tau_bound 1 n) (le_tau Nat.one_pos h)

private theorem threshold_delete {p q m : ℕ} (hm : 0 < m) (hqp : q ≠ p) :
    threshold (ordCompl[p] m) q ≤ threshold m q := by
  have h : ordCompl[q] (ordCompl[p] m) ≤ ordCompl[q] m :=
    Nat.le_of_dvd (Nat.ordCompl_pos q hm.ne')
      (Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.ordCompl_dvd m p) q)
  apply Nat.add_le_add (Nat.clog_mono_right q (Nat.mul_le_mul_left 2 h))
  rw [Nat.factorization_ordCompl m p, Finsupp.erase_ne hqp]

variable (L : ∀ (r s p a b D : ℕ), Nat.Prime p → 0 < a → 0 < r → 0 < s →
    Nat.Coprime (r*s) p → 2*r ≤ p^D → D + cost p a ≤ b →
    tau (r*p^a) (s*p^b) = p^a * tau r s)
include L

private theorem full_of_thresholds (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → threshold m q ≤ n.factorization q) :
    tau m n = 2*m := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases h1 : m = 1
    · simpa only [h1, mul_one] using width_one n
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hr := Nat.ordCompl_pos p hm.ne'
    have hs := Nat.ordCompl_pos p hn.ne'
    have small : ordCompl[p] m < m := by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      exact Nat.not_dvd_ordCompl hp hm.ne' (he.symm ▸ hd)
    have bound (q : ℕ) (hq : q.Prime) (hq' : q ∣ ordCompl[p] m) :
        threshold (ordCompl[p] m) q ≤ (ordCompl[p] n).factorization q := by
      have hqp : q ≠ p := by
        rintro rfl
        exact Nat.not_dvd_ordCompl hq hm.ne' hq'
      rw [Nat.factorization_ordCompl n p, Finsupp.erase_ne hqp]
      exact (threshold_delete hm hqp).trans (h q hq (hq'.trans (Nat.ordCompl_dvd m p)))
    have step := L _ _ p (m.factorization p) (n.factorization p) _ hp
      (hp.factorization_pos_of_dvd hm.ne' hd) hr hs
      ((Nat.coprime_ordCompl hp hm.ne').symm.mul_left (Nat.coprime_ordCompl hp hn.ne').symm)
      (Nat.le_pow_clog hp.one_lt _) (h p hp hd)
    have dec (k : ℕ) : ordCompl[p] k * ordProj[p] k = k :=
      Nat.div_mul_cancel (Nat.ordProj_dvd k p)
    rw [dec m, dec n, ih _ small _ hr hs bound] at step
    rw [step, mul_left_comm, Nat.ordProj_mul_ordCompl_eq_self m p]

/-- Every positive multiple of the explicit period achieves the upper bound. -/
theorem tau_full_of_period_dvd (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hd : period m ∣ n) : tau m n = 2*m := by
  apply full_of_thresholds L m n hm hn
  intro p hp hpm
  apply (hp.pow_dvd_iff_le_factorization hn.ne').mp
  exact (Finset.dvd_prod_of_mem (fun q => q ^ threshold m q)
    (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)).trans hd

theorem tau_full_period (m : ℕ) (hm : 0 < m) : tau m (period m) = 2*m :=
  tau_full_of_period_dvd L m _ hm (period_pos m) (dvd_refl _)

end Torus
