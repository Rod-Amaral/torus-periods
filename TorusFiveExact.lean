import TorusFiveDouble
import TorusFiveSucceeds

/-! Exact least period at width 125. -/
namespace Torus.Five
open Torus.Pencil Profile

theorem no_table125 : ¬ ∃ T : Data, Valid T := by
  rintro ⟨T,ht⟩
  obtain ⟨P⟩ := Sheet.exists_sheet ht
  obtain ⟨i,no⟩ := P.failed ht
  obtain ⟨h,l,q⟩ := P.succeeds ht i
  exact no h l q

theorem width125 : exactFormula 125 = 390625 :=
  finite125.mpr no_table125

theorem width125_iff {M : ℕ} : SetPeriod 125 M ↔ 0 < M ∧ 390625 ∣ M := by
  rw [period_iff_formula_dvd (by decide : 1 < 125),width125]

theorem least125 : IsLeast {M | SetPeriod 125 M} 390625 := by
  rw [← width125]
  exact (all_widths 125 (by decide)).1

theorem not_period : ¬ SetPeriod (5^3) (5^7) := by
  change ¬ SetPeriod 125 78125
  rw [width125_iff]
  decide

#print axioms no_table125
#print axioms width125
#print axioms width125_iff
#print axioms least125
#print axioms not_period
end Torus.Five
