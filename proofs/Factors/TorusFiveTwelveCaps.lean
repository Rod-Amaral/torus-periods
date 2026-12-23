import TorusFiveSixFinal

/-! Witnesses and amplification bounds at width twelve. -/
namespace Torus.Twelve
open Torus.BinaryCases Torus.BinaryCases.Six

set_option maxHeartbeats 6000000 in
theorem cap144 : HasCap 12 144 24 :=
  cert (m:=12) (b:=12) (t:=24)
    (T:=#[(0,108),(4,90),(8,120),(9,30),(1,42),(5,12),(6,60),(10,66),(2,24),
      (3,30),(7,114),(11,60),(0,109),(4,91),(8,121),(9,31),(1,43),(5,13),
      (6,61),(10,67),(2,25),(3,31),(7,115),(11,61)]) (by decide +kernel)

theorem base4 : tau 4 8 = 8 := by
  have h := power_full_iff (b:=3) Nat.prime_two (show 0 < 2 by decide)
  rw [formula_binary 2 (by decide),Nat.factorization_pow_self Nat.prime_two] at h
  exact h.mpr (by decide)

theorem amp2 : Amplifies 3 2 2 4 := by
  intro s hs
  rw [period3] at hs
  have div : s ∣ 3^2 := (Nat.mem_divisors.mp hs).1
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp div
  subst s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact Transfer.product 3 1 2 3 1 (by decide) (by decide) (by decide) (by decide)
      (by rw [one_column (by decide : 0 < 3)];decide) base4
  · exact Transfer.product 3 3 2 3 1 (by decide) (by decide) (by decide) (by decide)
      (by rw [plane 3 (by decide) (by decide)];decide) base4
  change tau 12 144 = 4*tau 3 9
  rw [base3]
  exact le_antisymm (tau_bound _ _) (le_tau (by decide) cap144)

theorem amp3 : Amplifies 4 3 1 3 := by
  apply transfer_amplifies (b:=2) (k:=1) (by decide) (by decide) (by decide) (by decide)
    (by decide) base3

theorem period4 : period 4 = 8 := by
  rw [show 4 = (2:ℕ)^2 by decide,period,Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two,Finset.prod_singleton,
    threshold,Nat.factorization_pow_self Nat.prime_two]
  decide

private theorem combine (g : ℕ → ℕ) {S : Finset ℕ}
    (hs : S = {2,3}) (h2 : g 2 = 4) (h3 : g 3 = 3) : (∏ q ∈ S, q^g q) = 432 := by
  rw [hs,Finset.prod_pair (by decide),h2,h3]
  decide

set_option maxHeartbeats 1200000 in
theorem formula_from_no72 (no72 : ¬ HasCap 12 72 24) : exactFormula 12 = 432 := by
  have hm : 1 < 12 := by decide
  obtain ⟨le,small⟩ := formula_period 12 hm
  have tw (b) : Amplifies 3 2 2 b ↔ (exactFormula 12).factorization 2 ≤ b :=
    amplification_iff (r:=3) (a:=2) (L:=exactFormula 12) Nat.prime_two (by decide) (by decide)
      (by decide) hm le.1 small
  have th (b) : Amplifies 4 3 1 b ↔ (exactFormula 12).factorization 3 ≤ b :=
    amplification_iff (r:=4) (p:=3) (a:=1) (L:=exactFormula 12) (by decide) (by decide)
      Nat.one_pos (by decide) hm le.1 small
  have fail2 : ¬ Amplifies 3 2 2 3 := by
    intro h
    have eq : tau 12 72 = 4*tau 3 9 := h 9 (by rw [period3];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩)
    rw [base3] at eq
    exact no72 (Eq.mp (congrArg (HasCap 12 72) eq) (tau_spec (by decide) (by decide)))
  have fail3 : ¬ Amplifies 4 3 1 2 := by
    intro h
    have eq : tau 12 72 = 3*tau 4 8 := h 8 (by rw [period4];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩)
    rw [base4] at eq
    exact no72 (Eq.mp (congrArg (HasCap 12 72) eq) (tau_spec (by decide) (by decide)))
  have facts : Nat.primeFactors 12 = {2,3} := by
    change Nat.primeFactors (2^2*3) = _
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two,
      (show Nat.Prime 3 by decide).primeFactors]
    simp
  have exp2 : exponent 12 2 = 4 := (exponent_eq hm le.1 small
    (by rw [facts];simp : 2 ∈ Nat.primeFactors 12)).trans
    (le_antisymm ((tw 4).mp amp2) (Nat.lt_of_not_ge (mt (tw 3).mpr fail2)))
  have exp3 : exponent 12 3 = 3 := (exponent_eq hm le.1 small
    (by rw [facts];simp : 3 ∈ Nat.primeFactors 12)).trans
    (le_antisymm ((th 3).mp amp3) (Nat.lt_of_not_ge (mt (th 2).mpr fail3)))
  exact combine (exponent 12) facts exp2 exp3

#print axioms cap144
#print axioms formula_from_no72
end Torus.Twelve
