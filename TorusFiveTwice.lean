import TorusFiveTwiceSmall
import TorusFiveDigitP23
import TorusFiveDigitH23

/-! Exact least periods at all widths twice a prime. -/
namespace Torus

theorem BinaryCases.width46 : exactFormula 46 = 16928 :=
  BinaryCases.width32 (p:=23) (by decide) (by decide) (by decide)
    BinaryCases.Rigid.doneP23 BinaryCases.Rigid.doneH23

theorem formula_twice_prime {p : ℕ} (hp : p.Prime) :
    exactFormula (2*p) = twicePeriod p :=
  twice_of_46 BinaryCases.width46 hp

theorem twice_prime_iff {p M : ℕ} (hp : p.Prime) :
    SetPeriod (2*p) M ↔ 0 < M ∧ twicePeriod p ∣ M := by
  rw [period_iff_formula_dvd (show 1 < 2*p by have := hp.two_le;omega),formula_twice_prime hp]

theorem twice_prime_least {p : ℕ} (hp : p.Prime) :
    IsLeast {M | SetPeriod (2*p) M} (twicePeriod p) := by
  rw [← formula_twice_prime hp]
  exact (all_widths _ (by have := hp.two_le;omega)).1

theorem twice_large {p : ℕ} (hp : p.Prime) (big : 17 ≤ p) :
    exactFormula (2*p) = 2^(Nat.clog 2 (p+1))*p^2 := by
  rw [formula_twice_prime hp,twicePeriod,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]

#print axioms BinaryCases.width46
#print axioms formula_twice_prime
#print axioms twice_prime_iff
#print axioms twice_prime_least
#print axioms twice_large
end Torus
