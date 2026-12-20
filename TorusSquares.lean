import TorusSqLines

/-!
# The exact least period at odd prime-square widths

For an odd prime p, every period at any width divisible exactly twice by p
is divisible by p⁵. This is sharp at width p².
-/
namespace Torus

variable {m p M : ℕ}

theorem square_factor_dvd (hm : 1 < m) (hp : p.Prime) (ho : 2 < p)
    (he : m.factorization p = 2) (h : SetPeriod m M) : p^5 ∣ M := by
  have hm0 : m ≠ 0 := by omega
  have hM := (setPeriod_iff hm).mp h
  have hd : p^1 ∣ m := (hp.pow_dvd_iff_le_factorization hm0).mpr (by omega)
  rw [pow_one] at hd
  have hf := full_component hm hM (Nat.mem_primeFactors.mpr ⟨hp,hd,hm0⟩)
  rw [he] at hf
  apply (hp.pow_dvd_iff_le_factorization hM.1.ne').mpr
  by_contra! hle
  have le := mono_height (Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt)
    (Nat.pow_pos hp.pos (n:=M.factorization p))
    (pow_dvd_pow p (show M.factorization p ≤ 4 by omega))
  rw [hf] at le
  exact (Square.no_full hp ho).not_ge le

theorem odd_square_period (hp : p.Prime) (ho : 2 < p) : SetPeriod (p^2) (p^5) := by
  have hm := Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt
  have he : period (p^2) = p^5 := by
    rw [period,Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp, Finset.prod_singleton,
      threshold,Nat.ordCompl_self_pow hp,mul_one,Nat.clog_eq_one le_rfl ho.le,
      Nat.factorization_pow_self hp,cost,ite_eq_right ho.ne']
  apply (setPeriod_iff hm).mpr
  rw [← he]
  exact ⟨period_pos _,fun n hn => periodic _ n hm hn⟩

theorem formula_odd_square (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    exactFormula (p^2) = p^5 := by
  have hm := Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt
  obtain ⟨h,div⟩ := all_widths _ hm
  exact Nat.dvd_antisymm (div _ (odd_square_period hp ho))
    (square_factor_dvd hm hp ho (Nat.factorization_pow_self hp) h.1)

theorem odd_square_least (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    IsLeast {M | SetPeriod (p^2) M} (p^5) := by
  rw [← formula_odd_square p hp ho]
  exact (all_widths _ (Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt)).1

theorem odd_square_iff (hp : p.Prime) (ho : 2 < p) :
    SetPeriod (p^2) M ↔ 0 < M ∧ p^5 ∣ M := by
  rw [period_iff_formula_dvd (Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt),
    formula_odd_square p hp ho]

theorem width9 : IsLeast {M | SetPeriod 9 M} 243 := odd_square_least 3 (by decide) (by decide)
theorem width25 : IsLeast {M | SetPeriod 25 M} 3125 := odd_square_least 5 (by decide) (by decide)
theorem width49 : IsLeast {M | SetPeriod 49 M} 16807 := odd_square_least 7 (by decide) (by decide)

#print axioms square_factor_dvd
#print axioms formula_odd_square
#print axioms odd_square_least
#print axioms odd_square_iff
#print axioms width9
#print axioms width25
#print axioms width49
end Torus
