import TorusFiveExact
import TorusPrimeCubes
import TorusShortCubes

/-! A least period formula for every prime-cube width. -/
namespace Torus
variable {p M : ℕ}

def cubeExponent (p : ℕ) := if p=2 then 5 else if p=5 then 8 else 7

theorem formula_all_prime_cubes (hp : p.Prime) :
    exactFormula (p^3) = p^(cubeExponent p) := by
  by_cases large : 7 ≤ p
  · rw [cubeExponent,ite_eq_right (by omega : p ≠ 2),ite_eq_right (by omega : p ≠ 5)]
    exact formula_prime_cube hp large
  have cases : p=2 ∨ p=3 ∨ p=5 := by
    have low := hp.two_le
    have a : p ≠ 4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hp
    have b : p ≠ 6 := by rintro rfl;exact (by decide : ¬ Nat.Prime 6) hp
    omega
  rcases cases with rfl|rfl|rfl
  · exact formula_binary 3 (by decide)
  · exact Short.width27
  exact Five.width125

theorem all_prime_cubes_least (hp : p.Prime) :
    IsLeast {M | SetPeriod (p^3) M} (p^(cubeExponent p)) := by
  rw [← formula_all_prime_cubes hp]
  exact (all_widths _ (Nat.one_lt_pow (by decide : 3 ≠ 0) hp.one_lt)).1

theorem all_prime_cubes_iff (hp : p.Prime) :
    SetPeriod (p^3) M ↔ 0 < M ∧ p^(cubeExponent p) ∣ M := by
  rw [period_iff_formula_dvd (Nat.one_lt_pow (by decide : 3 ≠ 0) hp.one_lt),
    formula_all_prime_cubes hp]

#print axioms formula_all_prime_cubes
#print axioms all_prime_cubes_least
#print axioms all_prime_cubes_iff
end Torus
