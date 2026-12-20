import TorusBase
import Mathlib.Data.Nat.Log

/-!
# From stabilization at one prime to a global period

Only the exponents above their individual thresholds need to change.
Clipping one exponent at a time leaves the gcd with the proposed period
unchanged. This argument also applies to every multiple of the period.
-/

namespace Torus

/-- The threshold for a prime divisor of the fixed width. -/
def threshold (m p : ℕ) : ℕ :=
  Nat.clog p (2 * ordCompl[p] m) + cost p (m.factorization p)

/-- An effective period. No minimality is asserted. -/
def period (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ threshold m p

theorem period_pos (m : ℕ) : 0 < period m := by
  apply Nat.pos_of_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private theorem decompose (n p : ℕ) : ordCompl[p] n * ordProj[p] n = n :=
  Nat.div_mul_cancel (Nat.ordProj_dvd n p)

/-- Replace the p-part of n by the smaller p-part of P. -/
private theorem clip_gcd {n P p : ℕ} (hP : 0 < P)
    (h : P.factorization p ≤ n.factorization p) :
    Nat.gcd (ordCompl[p] n * ordProj[p] P) P = Nat.gcd n P := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans ?_) (Nat.gcd_dvd_right _ _)
    exact (Nat.mul_dvd_mul_left (ordCompl[p] n) (pow_dvd_pow p h)).trans
      (dvd_of_eq (decompose n p))
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact (dvd_of_eq (decompose (Nat.gcd n P) p).symm).trans (Nat.mul_dvd_mul
      (Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.gcd_dvd_left n P) p)
      (Nat.ordProj_dvd_ordProj_of_dvd hP.ne' (Nat.gcd_dvd_right n P) p))

section

variable (L : ∀ (r s p a b D : ℕ), Nat.Prime p → 0 < a → 0 < r → 0 < s →
    Nat.Coprime (r*s) p → 2*r ≤ p^D → D + cost p a ≤ b →
    tau (r*p^a) (s*p^b) = p^a * tau r s)
    (strip : ∀ (m n x : ℕ), 0 < m → 0 < n → 0 < x →
      Nat.Coprime (m*n) x → tau m (n*x) = tau m n)

include L strip

private theorem clip_tau {m n P p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : p.Prime)
    (h : P.factorization p ≤ n.factorization p)
    (bound : p ∣ m → threshold m p ≤ P.factorization p) :
    tau m n = tau m (ordCompl[p] n * ordProj[p] P) := by
  have hr := Nat.ordCompl_pos p hm.ne'
  have hs := Nat.ordCompl_pos p hn.ne'
  have cs := (Nat.coprime_ordCompl hp hn.ne').symm
  by_cases hd : p ∣ m
  · have cr := (Nat.coprime_ordCompl hp hm.ne').symm
    have eq (b : ℕ) (hb : threshold m p ≤ b) :
        tau m (ordCompl[p] n * p^b) = ordProj[p] m * tau (ordCompl[p] m) (ordCompl[p] n) := by
      have e := L _ _ p (m.factorization p) b _ hp (hp.factorization_pos_of_dvd hm.ne' hd)
        hr hs (cr.mul_left cs) (Nat.le_pow_clog hp.one_lt _) hb
      rw [decompose m p] at e
      exact e
    exact (congrArg (tau m) (decompose n p).symm).trans
      ((eq _ ((bound hd).trans h)).trans (eq _ (bound hd)).symm)
  · have c := (hp.coprime_iff_not_dvd.mpr hd).symm.mul_left cs
    have eq (b : ℕ) := strip m (ordCompl[p] n) (p^b) hm hs
      (Nat.pow_pos hp.pos) (c.pow_right b)
    exact (congrArg (tau m) (decompose n p).symm).trans ((eq _).trans (eq _).symm)

/-- The cap number factors through the gcd with any positive multiple of the period. -/
theorem tau_gcd_of_period_dvd (m n P : ℕ) (hm : 0 < m) (hn : 0 < n) (hP : 0 < P)
    (hd : period m ∣ P) : tau m n = tau m (Nat.gcd n P) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ∣ P
    · rw [Nat.gcd_eq_left h]
    obtain ⟨p, hp⟩ : ∃ p, P.factorization p < n.factorization p := by
      by_contra! hle
      exact h ((Nat.factorization_le_iff_dvd hn.ne' hP.ne').mp hle)
    have prime : p.Prime := by
      by_contra np
      rw [Nat.factorization_eq_zero_of_not_prime n np] at hp
      exact Nat.not_lt_zero _ hp
    have bound (dvd : p ∣ m) : threshold m p ≤ P.factorization p := by
      apply (prime.pow_dvd_iff_le_factorization hP.ne').mp
      exact (Finset.dvd_prod_of_mem (fun q => q ^ threshold m q)
        (Nat.mem_primeFactors.mpr ⟨prime, dvd, hm.ne'⟩)).trans hd
    have hs := Nat.ordCompl_pos p hn.ne'
    have small : ordCompl[p] n * ordProj[p] P < n :=
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right prime.one_lt hp) hs).trans_eq
        (decompose n p)
    exact (clip_tau L strip hm hn prime hp.le bound).trans
      ((ih _ small (Nat.mul_pos hs (Nat.ordProj_pos P p))).trans
        (congrArg (tau m) (clip_gcd hP hp.le)))

theorem tau_gcd_period (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    tau m n = tau m (Nat.gcd n (period m)) :=
  tau_gcd_of_period_dvd L strip m n _ hm hn (period_pos m) (dvd_refl _)

theorem tau_periodic (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    tau m (n + period m) = tau m n := by
  rw [tau_gcd_period L strip m (n + period m) hm (Nat.add_pos_left hn _),
    Nat.gcd_add_self_left, ← tau_gcd_period L strip m n hm hn]

end
end Torus
