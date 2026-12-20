import TorusLinearPrime
import TorusSquares
import TorusFivePrimeCubes

/-! Some direct consequences of the improved range. -/
namespace Torus
variable {q a p M : ℕ}

theorem mixed_all_large (hq : q.Prime) (seven : 7 ≤ q) (ha : 2 ≤ a)
    (hp : p.Prime) (large : 2*q^a < p) :
    exactFormula (q^a*p) = exactFormula (q^a)*q^(Nat.clog q (p+1)-1)*p^2 := by
  have sq : q^2 ≤ q^a := Nat.pow_le_pow_right hq.pos ha
  have ar : 12*q+4 ≤ 2*q^2 := by nlinarith
  exact Linear.formula hq (by omega) hp (.inr (by omega)) large

theorem mixed_primes_odd (hq : q.Prime) (ho : 2 < q) (hp : p.Prime) (gap : 12*q+4 ≤ p) :
    exactFormula (q*p) = q^(Nat.clog q (p+1)+1)*p^2 := by
  have e := Linear.formula (a:=1) hq (by decide) hp (.inr gap) (by rw [pow_one];omega)
  have hc : 0 < Nat.clog q (p+1) := by
    have := Nat.le_pow_clog hq.one_lt (p+1)
    by_contra! h
    rw [show Nat.clog q (p+1)=0 by omega,pow_zero] at this
    omega
  rw [pow_one, formula_odd_prime q hq ho,← pow_add,
    show 2+(Nat.clog q (p+1)-1)=Nat.clog q (p+1)+1 by omega] at e
  exact e

theorem mixed_squares_odd (hq : q.Prime) (ho : 2 < q) (hp : p.Prime)
    (gap : 12*q+4 ≤ p) (large : 2*q^2 < p) :
    exactFormula (q^2*p) = q^5*q^(Nat.clog q (p+1)-1)*p^2 := by
  rw [Linear.formula hq (by decide : 0 < 2) hp (.inr gap) large, formula_odd_square q hq ho]

theorem mixed_squares_seven (hq : q.Prime) (seven : 7 ≤ q) (hp : p.Prime)
    (large : 2*q^2 < p) :
    exactFormula (q^2*p) = q^5*q^(Nat.clog q (p+1)-1)*p^2 := by
  rw [mixed_all_large hq seven (by decide : 2 ≤ 2) hp large, formula_odd_square q hq (by omega)]

theorem mixed_cubes_odd (hq : q.Prime) (ho : 2 < q) (hp : p.Prime)
    (large : 2*q^3 < p) :
    exactFormula (q^3*p) = q^(cubeExponent q)*q^(Nat.clog q (p+1)-1)*p^2 := by
  have gap : 12*q+4 ≤ p := by
    have hh : q^2 ≥ 9 := by nlinarith
    have : q*9 ≤ q^3 := by rw [pow_succ']; exact Nat.mul_le_mul_left q hh
    omega
  rw [Linear.formula hq (by decide : 0 < 3) hp (.inr gap) large, formula_all_prime_cubes hq]

theorem width123 : exactFormula 123 = 408483 :=
  mixed_primes_odd (q:=3) (p:=41) (by decide) (by decide) (by decide) (by decide)

theorem width369 : exactFormula 369 = 11029041 :=
  mixed_squares_odd (q:=3) (p:=41) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem width335 : exactFormula 335 = 2805625 :=
  mixed_primes_odd (q:=5) (p:=67) (by decide) (by decide) (by decide) (by decide)

theorem width1675 : exactFormula 1675 = 350703125 :=
  mixed_squares_odd (q:=5) (p:=67) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem width4949 : exactFormula 4949 = 8400962143 :=
  mixed_squares_odd (q:=7) (p:=101) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem width1507 : exactFormula 1507 = 274796929 :=
  mixed_primes_odd (q:=11) (p:=137) (by decide) (by decide) (by decide) (by decide)

#print axioms mixed_all_large
#print axioms mixed_primes_odd
#print axioms mixed_squares_odd
#print axioms mixed_squares_seven
#print axioms mixed_cubes_odd
#print axioms width4949
end Torus
