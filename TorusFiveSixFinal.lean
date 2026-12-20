import TorusFiveSixNo
import TorusFiveSixUpper

/-! The width-six value reported in Henriksson, Theorem 8. -/
namespace Torus.BinaryCases.Six

theorem fail2 : ¬ Amplifies 3 2 1 1 := by
  intro h
  have eq : tau 6 18 = 2*tau 3 9 := h 9 (by rw [period3];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩)
  rw [base3] at eq
  apply no18
  exact Eq.mp (congrArg (HasCap 6 18) eq) (tau_spec (by decide) (by decide))

theorem fail3 : ¬ Amplifies 2 3 1 2 := by
  intro h
  have eq : tau 6 18 = 3*tau 2 2 := h 2 (by rw [period2];exact Nat.mem_divisors.mpr ⟨dvd_refl _,by decide⟩)
  rw [base2] at eq
  apply no18
  exact Eq.mp (congrArg (HasCap 6 18) eq) (tau_spec (by decide) (by decide))

private theorem combine (g : ℕ → ℕ) {S : Finset ℕ}
    (hs : S = {2,3}) (h2 : g 2 = 2) (h3 : g 3 = 3) : (∏ q ∈ S, q^g q) = 108 := by
  rw [hs,Finset.prod_pair (by decide),h2,h3]
  decide

theorem width6 : exactFormula 6 = 108 := by
  have hm : 1 < 6 := by decide
  obtain ⟨le,small⟩ := formula_period 6 hm
  have tw (b) : Amplifies 3 2 1 b ↔ (exactFormula 6).factorization 2 ≤ b :=
    amplification_iff (r:=3) (a:=1) (L:=exactFormula 6) Nat.prime_two (by decide) Nat.one_pos (by decide) hm le.1 small
  have th (b) : Amplifies 2 3 1 b ↔ (exactFormula 6).factorization 3 ≤ b :=
    amplification_iff (r:=2) (p:=3) (a:=1) (L:=exactFormula 6) (by decide) (by decide) Nat.one_pos (by decide) hm le.1 small
  have facts : Nat.primeFactors 6 = {2,3} := by
    change Nat.primeFactors (2*3) = _
    rw [Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,
      (show Nat.Prime 3 by decide).primeFactors]
    simp
  have exp2 : exponent 6 2 = 2 := (exponent_eq hm le.1 small
    (by rw [facts];simp : 2 ∈ Nat.primeFactors 6)).trans
    (le_antisymm ((tw 2).mp amp2) (Nat.lt_of_not_ge (mt (tw 1).mpr fail2)))
  have exp3 : exponent 6 3 = 3 := (exponent_eq hm le.1 small
    (by rw [facts];simp : 3 ∈ Nat.primeFactors 6)).trans
    (le_antisymm ((th 3).mp amp3) (Nat.lt_of_not_ge (mt (th 2).mpr fail3)))
  exact combine (exponent 6) facts exp2 exp3

theorem width6_iff {M : ℕ} : SetPeriod 6 M ↔ 0 < M ∧ 108 ∣ M :=
  (period_iff_formula_dvd (by decide : 1 < 6)).trans
    (and_congr_right fun _ => iff_of_eq (congrArg (fun a => a ∣ M) width6))

#print axioms width6_iff
end Torus.BinaryCases.Six
