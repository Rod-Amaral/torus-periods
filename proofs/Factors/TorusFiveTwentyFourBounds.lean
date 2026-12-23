import TorusFiveTwentyFourImpossible
import TorusFiveTwentyFourCaps

namespace Torus.TwentyFour
open Torus.BinaryCases.Six

theorem period8 : period 8 = 32 := by
  rw [show 8 = (2:ℕ)^3 by decide,period,Nat.primeFactors_prime_pow (by decide : 3 ≠ 0) Nat.prime_two,
    Finset.prod_singleton,threshold,Nat.factorization_pow_self Nat.prime_two]
  decide

private theorem combine (g : ℕ → ℕ) {S : Finset ℕ}
    (hs : S = {2,3}) (h2 : g 2 = 6) : (∏ q ∈ S, q^g q) = 64*3^(g 3) := by
  rw [hs,Finset.prod_pair (by decide),h2,show (2:ℕ)^6=64 by decide]

set_option maxHeartbeats 1500000 in
theorem decomposition : exactFormula 24 = 64*3^(exponent 24 3) ∧
    3 ≤ exponent 24 3 ∧ exponent 24 3 ≤ 4 ∧
    (exponent 24 3 = 3 ↔ Amplifies 8 3 1 3) := by
  have hm : 1 < 24 := by decide
  obtain ⟨le,small⟩ := formula_period 24 hm
  have tw (b) : Amplifies 3 2 3 b ↔ (exactFormula 24).factorization 2 ≤ b :=
    amplification_iff (r:=3) (a:=3) (L:=exactFormula 24) Nat.prime_two (by decide) (by decide)
      (by decide) hm le.1 small
  have th (b) : Amplifies 8 3 1 b ↔ (exactFormula 24).factorization 3 ≤ b :=
    amplification_iff (r:=8) (p:=3) (a:=1) (L:=exactFormula 24) (by decide) (by decide)
      Nat.one_pos (by decide) hm le.1 small
  have fail2 : ¬ Amplifies 3 2 3 5 := by
    intro h
    have eq : tau 24 288 = 8*tau 3 9 := h 9 (by rw [period3];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩)
    rw [base3] at eq
    exact no288 (Eq.mp (congrArg (HasCap 24 288) eq) (tau_spec (by decide) (by decide)))
  have fail3 : ¬ Amplifies 8 3 1 2 := by
    intro h
    have eq : tau 24 288 = 3*tau 8 32 := h 32 (by rw [period8];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩)
    rw [base8] at eq
    exact no288 (Eq.mp (congrArg (HasCap 24 288) eq) (tau_spec (by decide) (by decide)))
  have facts : Nat.primeFactors 24 = {2,3} := by
    change Nat.primeFactors (2^3*3) = _
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide : 3 ≠ 0) Nat.prime_two,
      (show Nat.Prime 3 by decide).primeFactors]
    simp
  have exp2 : exponent 24 2 = 6 := (exponent_eq hm le.1 small
    (by rw [facts];simp : 2 ∈ Nat.primeFactors 24)).trans
    (le_antisymm ((tw 6).mp amp2) (Nat.lt_of_not_ge (mt (tw 5).mpr fail2)))
  have exp3 := exponent_eq hm le.1 small (by rw [facts];simp : 3 ∈ Nat.primeFactors 24)
  refine ⟨combine (exponent 24) facts exp2,?_⟩
  have lower := Nat.lt_of_not_ge (mt (th 2).mpr fail3)
  have upper := (th 4).mp amp3
  rw [exp3,th 3]
  omega

theorem choices : exactFormula 24 = 1728 ∨ exactFormula 24 = 5184 := by
  obtain ⟨h,a,c,_⟩ := decomposition
  have e : exponent 24 3=3 ∨ exponent 24 3=4 := by omega
  rw [h]
  rcases e with e|e <;> rw [e] <;> decide

#print axioms decomposition
#print axioms choices
end Torus.TwentyFour
