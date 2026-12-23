import TorusFiveStretchWidth
import TorusFiveTwice
import TorusFivePrimeCubes

/-! Some products with three distinct prime divisors. -/
namespace Torus
variable {p r s M : ℕ}

theorem twice_times_cube (hp : p.Prime) (hr : r.Prime) (co : (2*p).Coprime r)
    (periodic : SetPeriod (2*p*r^3) M) :
    twicePeriod p * r^(cubeExponent r) ∣ M := by
  have two : 1 < 2*p := by have := hp.two_le; omega
  have rh := Nat.one_lt_pow (by decide : 3 ≠ 0) hr.one_lt
  have h := coprime_product_all two rh (co.pow_right 3) periodic
  rwa [formula_twice_prime hp,formula_all_prime_cubes hr] at h

theorem divisor750 (h : SetPeriod 750 M) : 42187500 ∣ M :=
  twice_times_cube (p:=3) (r:=5) (by decide) (by decide) (by decide) h

theorem divisor4250 (h : SetPeriod 4250 M) : 3612500000 ∣ M := by
  have w := twice_times_cube (p:=17) (r:=5) (by decide) (by decide) (by decide) h
  exact w

#print axioms twice_times_cube
#print axioms divisor750
#print axioms divisor4250
end Torus
