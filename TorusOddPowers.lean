import TorusTreeSelect
import TorusSeven

/-!
For each odd prime p appearing at least twice in a width, every
period contains at least one more factor of p than the square of
the width. The new lower bound and the block construction meet at 343.
-/
namespace Torus

variable {m M p a : ℕ}

theorem odd_power_dvd (hm : 1 < m) (hp : p.Prime) (ho : 2 < p)
    (ha : 2 ≤ m.factorization p) (h : SetPeriod m M) :
    p^(2*m.factorization p+1) ∣ M := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := by omega
  have hM := (setPeriod_iff hm).mp h
  have hd : p^1 ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr (by omega)
  rw [pow_one] at hd
  have hf := full_component hm hM (Nat.mem_primeFactors.mpr ⟨hp,hd,hm0⟩)
  apply (hp.pow_dvd_iff_le_factorization hM.1.ne').mpr
  by_contra! hle
  have le := mono_height (Nat.one_lt_pow (by omega : m.factorization p ≠ 0) hp.one_lt)
    (Nat.pow_pos hp.pos (n:=M.factorization p))
    (pow_dvd_pow p (show M.factorization p ≤ 2*m.factorization p by omega))
  rw [hf] at le
  exact (Tree.strict ho ha).not_ge le

def repeatedOddPrimes (m : ℕ) :=
  m.primeFactors.filter fun p => 2 < p ∧ 2 ≤ m.factorization p

theorem odd_power_divisor (hm : 1 < m) (h : SetPeriod m M) :
    m^2 * (∏ p ∈ repeatedOddPrimes m, p) ∣ 2*M := by
  have div := period_square hm h
  have pos : 0 < 2*M := Nat.mul_pos (by decide) ((setPeriod_iff hm).mp h).1
  have qpos := Nat.div_pos (Nat.le_of_dvd pos div) (Nat.pow_pos (show 0 < m by omega))
  nth_rw 1 [← Nat.mul_div_cancel' div]
  apply mul_dvd_mul_left
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.prime
  · intro p hpm
    obtain ⟨hpm',ho,ha⟩ := Finset.mem_filter.mp hpm
    have hp := (Nat.mem_primeFactors.mp hpm').1
    have lo := (hp.pow_dvd_iff_le_factorization pos.ne').mp
      (dvd_mul_of_dvd_right (odd_power_dvd hm hp ho ha h) 2)
    have h1 : p^1 ∣ 2*M/m^2 := by
      apply (hp.pow_dvd_iff_le_factorization qpos.ne').mpr
      rw [Nat.factorization_div div,Finsupp.tsub_apply,Nat.factorization_pow,
        smul_apply,smul_eq_mul]
      omega
    rwa [pow_one] at h1

theorem formula343 : exactFormula 343 = 823543 := by
  have hm : 1 < 343 := by decide
  obtain ⟨h,least⟩ := all_widths _ hm
  have he : (343:ℕ).factorization 7 = 3 :=
    Nat.factorization_pow_self (n:=3) (by decide : Nat.Prime 7)
  have lo := odd_power_dvd hm (by decide : Nat.Prime 7) (by decide)
    (by rw [he]; decide) h.1
  rw [he] at lo
  exact Nat.dvd_antisymm (least _ width343_period) lo

theorem width343 : IsLeast {M | SetPeriod 343 M} 823543 := by
  rw [← formula343]
  exact (all_widths 343 (by decide)).1

theorem width343_iff : SetPeriod 343 M ↔ 0 < M ∧ 823543 ∣ M := by
  rw [period_iff_formula_dvd (by decide : 1 < 343),formula343]

#print axioms odd_power_dvd
#print axioms odd_power_divisor
#print axioms formula343
#print axioms width343
#print axioms width343_iff
end Torus
