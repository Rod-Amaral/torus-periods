import TorusFiveTwentyFourBounds
import TorusFiveTwentyFour432
import TorusFiveTwentyFour864

/-! Two small upper bounds would decide the last exponent. -/
namespace Torus.TwentyFour
open Torus.BinaryCases.Six

theorem at_small (i : ℕ) (hi : 2^i ≤ 4) :
    tau (8*3^1) (2^i*3^3) = 3^1*tau 8 (2^i) := by
  have pos : 0 < 2^i := by positivity
  apply Transfer.product 8 (2^i) 1 2 1 (by decide) (by decide) pos _ _ base3
  · exact (show Nat.Coprime 8 3 by decide).mul_left ((show Nat.Coprime 2 3 by decide).pow_left i)
  rw [transpose_tau (by decide) pos]
  have z := tau_bound (2^i) 8
  norm_num
  omega

theorem reach3 (sq : tau 8 8 ≤ 9) (rc : tau 8 16 ≤ 11) : Amplifies 8 3 1 3 := by
  intro s hs
  rw [period8] at hs
  have div : s ∣ 2^5 := (Nat.mem_divisors.mp hs).1
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  subst s
  by_cases sm : i≤2
  · exact at_small i (Nat.pow_le_pow_right (by decide : 0<2) sm)
  rcases (show i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl
  · exact Transfer.product 8 8 1 2 1 (by decide) (by decide) (by decide) (by decide) sq base3
  · refine le_antisymm (amplify_bound (p:=3) (by decide) (by decide : 0<8)
      (by decide : 0<2^4) (by decide) 1 3) ?_
    exact (Nat.mul_le_mul_left 3 rc).trans (le_tau (by decide) cap432)
  refine le_antisymm (amplify_bound (p:=3) (by decide) (by decide : 0<8)
    (by decide : 0<2^5) (by decide) 1 3) ?_
  exact (Nat.mul_le_mul_left 3 base8.le).trans (le_tau (by decide) cap864)

theorem conditional24 (sq : tau 8 8 ≤ 9) (rc : tau 8 16 ≤ 11) : exactFormula 24 = 1728 := by
  obtain ⟨h,_,_,e⟩ := decomposition
  rw [h,e.mpr (reach3 sq rc)]
  decide

theorem conditional24_iff (sq : tau 8 8 ≤ 9) (rc : tau 8 16 ≤ 11) {M : ℕ} :
    SetPeriod 24 M ↔ 0 < M ∧ 1728 ∣ M :=
  (period_iff_formula_dvd (by decide : 1 < 24)).trans
    (and_congr_right fun _ => iff_of_eq (congrArg (fun t => t ∣ M) (conditional24 sq rc)))

#print axioms conditional24_iff
end Torus.TwentyFour
