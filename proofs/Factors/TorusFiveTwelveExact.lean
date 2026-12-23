import TorusFiveTwelveImpossible
import TorusFiveTwelveCaps

/-! The exact least period at width twelve. -/
namespace Torus.Twelve
theorem width12 : exactFormula 12 = 432 := formula_from_no72 no72

theorem width12_iff {M : ℕ} : SetPeriod 12 M ↔ 0 < M ∧ 432 ∣ M :=
  (period_iff_formula_dvd (by decide : 1 < 12)).trans
    (and_congr_right fun _ => iff_of_eq (congrArg (fun t => t ∣ M) width12))

#print axioms width12
#print axioms width12_iff
end Torus.Twelve
