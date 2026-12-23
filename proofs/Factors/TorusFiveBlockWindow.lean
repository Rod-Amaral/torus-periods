import TorusFiveBlockOptions
import TorusFivePrimeDensity

/-! Discard the bottom of the complementary divisor table by a size estimate.
The first full height also discards its upper tail. -/
namespace Torus.Block
open Pencil
variable {q a p k d : ℕ}

theorem window (hq : q.Prime) (ha : 0<a) (hp : p.Prime) (odd : 2<p) (co : q.Coprime p)
    (small : tau (q^a) (q^d) ≤ p^(k+1)) :
    (exactFormula (q^a*p)).factorization p ≤ 2+k ↔
      ∀ i, d < i → i ≤ heightIndex q a →
        tau (q^a*p) (q^i*p^(2+k)) = p*tau (q^a) (q^i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pos := Nat.pow_pos hq.pos (n:=a)
  have size := Nat.one_lt_pow ha.ne' hq.one_lt
  have hm := size.trans_le (Nat.le_mul_of_pos_right (q^a) hp.pos)
  have pos' (i : ℕ) := Nat.pow_pos hq.pos (n:=i)
  have cp (i : ℕ) := (co.pow_left a).mul_left (co.pow_left i)
  obtain ⟨per,least⟩ := formula_period _ hm
  have iff : Amplifies (q^a) p 1 (2+k) ↔ (exactFormula (q^a*p)).factorization p ≤ 2+k :=
    amplification_iff hp pos Nat.one_pos (co.pow_left a) (by rwa [pow_one])
      (show IsPeriod (q^a*p^1) (exactFormula (q^a*p)) by rw [pow_one];exact per.1)
      (by rw [pow_one];exact least)
  rw [←iff]
  constructor
  · intro test i _ _
    simpa only [pow_one] using test.up hp pos (pos' i) (cp i) (by rwa [pow_one]) (le_refl _)
  intro h
  have low (i : ℕ) (hi : i≤d) :
      tau (q^a*p) (q^i*p^(2+k)) = p*tau (q^a) (q^i) := by
    have le := (mono_height size (pos' i) (pow_dvd_pow _ hi)).trans small
    have peak : tau (p^1) (p^2) = 2*p^1 := by simpa using BinaryLift.maximal hp odd
    simpa only [pow_one] using Transfer.product (q^a) (q^i) 1 2 k Nat.one_pos pos
      (pos' i) (cp i) le peak
  have mid (i) (hi : i≤heightIndex q a) :
      tau (q^a*p) (q^i*p^(2+k)) = p*tau (q^a) (q^i) := by
    rcases le_or_gt i d with v|v
    · exact low i v
    exact h i v hi
  intro s hs
  have primary : period (q^a) = q^(threshold (q^a) q) := by
    rw [period,Nat.primeFactors_prime_pow ha.ne' hq,Finset.prod_singleton]
  rw [primary] at hs
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow hq).mp (Nat.mem_divisors.mp hs).1
  subst s
  rw [pow_one]
  rcases le_or_gt i (heightIndex q a) with hi|hi
  · exact mid i hi
  have peak : tau (q^a) (q^(heightIndex q a))=2*q^a := (power_full_iff hq ha).mpr le_rfl
  have eq := mid _ le_rfl
  rw [peak] at eq
  refine le_antisymm ?_ ?_
  · simpa only [pow_one] using amplify_bound hp pos (pos' i) (cp i) 1 (2+k)
  exact (Nat.mul_le_mul_left p (tau_bound _ _)).trans (eq.ge.trans
    (mono_height hm (Nat.mul_pos (pos' _) (Nat.pow_pos hp.pos))
      (Nat.mul_dvd_mul_right (pow_dvd_pow _ hi.le) _)))

#print axioms window
end Torus.Block
