import TorusPowerPrime
import TorusShortCubes

/-! Explicit corollaries of the product formula. -/
namespace Torus.Tall
variable {q a p : ℕ}

theorem binary (ha : 0 < a) (hp : p.Prime) (big : 8*(2^a)^3 < p) :
    exactFormula (2^a*p) = 2^(2*a-1) * 2^(Nat.clog 2 (p+1)-1) * p^2 := by
  rw [formula Nat.prime_two ha hp big,formula_binary a ha]

theorem square (hq : q.Prime) (odd : 2 < q) (hp : p.Prime) (big : 8*(q^2)^3 < p) :
    exactFormula (q^2*p) = q^5 * q^(Nat.clog q (p+1)-1) * p^2 := by
  rw [formula hq (by decide : 0 < 2) hp big,formula_odd_square q hq odd]

theorem cube (hq : q.Prime) (odd : 2 < q) (ne : q ≠ 5) (hp : p.Prime) (big : 8*(q^3)^3 < p) :
    exactFormula (q^3*p) = q^7 * q^(Nat.clog q (p+1)-1) * p^2 := by
  rw [formula hq (by decide : 0 < 3) hp big]
  have e : exactFormula (q^3) = q^7 := by
    by_cases h : 7 ≤ q
    · exact formula_prime_cube hq h
    have q3 : q = 3 := by
      have n4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
      have n6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
      omega
    subst q
    exact Short.width27
  rw [e]

theorem width2084 : exactFormula 2084 = 1111822336 := by
  have v := binary (a:=2) (p:=521) (by decide) (by decide +kernel) (by decide)
  rw [show Nat.clog 2 (521+1) = 10 by decide] at v
  exact v

set_option maxRecDepth 16384 in
theorem width52551 : exactFormula 52551 = 18118907470161 := by
  have v := square (q:=3) (p:=5839) (by decide) (by decide) (by decide +kernel) (by decide)
  rw [show Nat.clog 3 (5839+1) = 8 by decide] at v
  exact v

#print axioms binary
#print axioms square
#print axioms cube
#print axioms width2084
#print axioms width52551
end Torus.Tall
