import TorusFivePrimeCubes
import TorusLinearPrime

/-! A cube of any prime times a larger prime. -/
namespace Torus.Linear
variable {q p M : ℕ}

theorem cube_range (hq : q.Prime) (hp : p.Prime) (large : 2*q^3 < p)
    (tiny : q=2 → 29 ≤ p) : Range q p := by
  by_cases two : q=2
  · exact Or.inl ⟨two,tiny two⟩
  apply Or.inr
  by_cases three : q=3
  · subst q
    have ne : p ≠ 55 := by rintro rfl;exact (by decide : ¬ Nat.Prime 55) hp
    omega
  have four : 4 ≤ q := by have := hq.two_le;omega
  have step : 16*q ≤ q^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right q (Nat.pow_le_pow_left four 2)
  omega

theorem cube_product (hq : q.Prime) (hp : p.Prime) (large : 2*q^3 < p)
    (tiny : q=2 → 29 ≤ p) :
    exactFormula (q^3*p)=q^(cubeExponent q + (Nat.clog q (p+1)-1))*p^2 := by
  rw [formula hq (by decide : 0 < 3) hp (cube_range hq hp large tiny) large,
    formula_all_prime_cubes hq,pow_add]

theorem cube_product_iff (hq : q.Prime) (hp : p.Prime) (large : 2*q^3 < p)
    (tiny : q=2 → 29 ≤ p) :
    SetPeriod (q^3*p) M ↔ 0 < M ∧ (q^(cubeExponent q + (Nat.clog q (p+1)-1))*p^2) ∣ M := by
  have hm := (Nat.one_lt_pow (by decide : 3 ≠ 0) hq.one_lt).trans_le
    (Nat.le_mul_of_pos_right (q^3) hp.pos)
  rw [period_iff_formula_dvd hm,cube_product hq hp large tiny]

theorem width31375 : exactFormula 31375=3076220703125 := by
  have v := cube_product (q:=5) (p:=251) (by decide) (by decide +kernel)
    (by decide) (by decide)
  rw [show Nat.clog 5 (251+1) = 4 by decide] at v
  exact v

theorem width78875 : exactFormula 78875=97207275390625 := by
  have v := cube_product (q:=5) (p:=631) (by decide) (by decide +kernel)
    (by decide) (by decide)
  rw [show Nat.clog 5 (631+1) = 5 by decide] at v
  exact v

#print axioms cube_product
#print axioms cube_product_iff
#print axioms width31375
#print axioms width78875
end Torus.Linear
