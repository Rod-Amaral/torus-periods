import TorusFiveFixedBound

/-! Three distinct prime factors. -/
namespace Torus.Extension
open Finset
variable {p : ℕ}

theorem six_factors : Nat.primeFactors 6 = {2,3} := by
  change Nat.primeFactors (2*3) = _
  rw [Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,
    (show Nat.Prime 3 by decide).primeFactors]
  simp

theorem six_binary : Nat.factorization 6 2 = 1 := by
  change Nat.factorization (2*3) 2 = 1
  rw [Nat.factorization_mul (by decide) (by decide),add_apply,Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]

theorem six_ternary : Nat.factorization 6 3 = 1 := by
  change Nat.factorization (2*3) 3 = 1
  rw [Nat.factorization_mul (by decide) (by decide),add_apply,
    (show Nat.Prime 3 by decide).factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2)]

theorem six_comp2 : component 6 2 = 1 := by
  rw [component,six_binary,formula_binary 1 (by decide),Nat.factorization_pow_self Nat.prime_two]

theorem six_comp3 : component 6 3 = 2 := by
  rw [component,six_ternary,pow_one,formula_odd_prime 3 (by decide) (by decide),
    Nat.factorization_pow_self (by decide : Nat.Prime 3)]

theorem six_range (h : 41 ≤ p) : ∀ q ∈ Nat.primeFactors 6, Linear.Range q p := by
  rw [six_factors]
  intro q hq
  simp only [mem_insert,mem_singleton] at hq
  exact Or.inr (by omega)

theorem six_bound : fixedBound 6 = 12 := by
  rw [fixedBound,six_factors,prod_pair (by decide),six_binary,six_ternary]
  decide

theorem six_choices (hp : p.Prime) (h : 41 ≤ p) :
    ∃ d ∈ Nat.divisors 12,
      exactFormula (6*p) = p^2*(2^(Nat.clog 2 (p+1))*3^(1+Nat.clog 3 (p+1))) * d := by
  have b := finite_choices (m:=6) (by decide) hp (by omega) (six_range h)
  have e (k) (hk : 1 < k) := Nat.clog_pos hk (show 1 < p+1 by omega)
  have two := e 2 (by decide)
  have three := e 3 (by decide)
  rwa [six_bound,lo,six_factors,prod_pair (by decide),six_comp2,six_comp3,
    show 1+(Nat.clog 2 (p+1)-1)=Nat.clog 2 (p+1) by omega,
    show 2+(Nat.clog 3 (p+1)-1)=1+Nat.clog 3 (p+1) by omega] at b

theorem width498 : exactFormula 498 = 642826368 ∨ exactFormula 498 = 1285652736 := by
  have b := sandwich (m:=6) (p:=83) (by decide) (by decide) (by decide) (six_range (by decide))
  have a : lo 6 83 = 642826368 := by
    rw [lo,six_factors,prod_pair (by decide),six_comp2,six_comp3]
    decide
  have e : hi 6 83 = 642826368 * 2 := by
    rw [hi,six_factors,prod_pair (by decide),six_comp2,six_comp3,six_binary,six_ternary]
    decide
  rw [a,e] at b
  obtain ⟨⟨d,h⟩,dv⟩ := b
  rw [h] at dv
  have dd := (Nat.dvd_prime Nat.prime_two).mp ((mul_dvd_mul_iff_left (by decide : 642826368 ≠ 0)).mp dv)
  change exactFormula (6*83) = _ ∨ exactFormula (6*83) = _
  rw [h]
  rcases dd with rfl|rfl <;> decide

#print axioms six_choices
#print axioms width498
end Torus.Extension
