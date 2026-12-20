import TorusFiveBinaryBridge
import TorusFiveBinaryShapes
import TorusFiveBinarySquare

/-! Small binary widths and the obstruction at the first level. -/
namespace Torus.BinaryCases
variable {p : ℕ}

theorem first_obstruction (hp : p.Prime) (large : 7 ≤ p) :
    ¬ SetPeriod (2*p) (2*p^2) := by
  intro h
  have cap := need_cap (k:=1) hp (by omega) h
  rw [pow_one] at cap
  by_cases e : p = 7
  · subst p
    exact Seven.no_cap cap
  have big : 11 ≤ p := by
    by_contra! h
    rcases (show p = 8 ∨ p = 9 ∨ p = 10 by omega) with rfl|rfl|rfl <;>
      exact absurd hp (by decide)
  exact no_square hp big cap

theorem width14 : exactFormula 14 = 196 :=
  level (p:=7) (k:=1) (by decide) (by decide) period14 Seven.no_cap

theorem width14_iff {M : ℕ} : SetPeriod 14 M ↔ 0 < M ∧ 196 ∣ M := by
  rw [period_iff_formula_dvd (by decide : 1 < 14),width14]

theorem two_left (hp : p.Prime) (large : 7 ≤ p) (h : SetPeriod (2*p) (8*p^2)) :
    exactFormula (2*p) = 4*p^2 ∨ exactFormula (2*p) = 8*p^2 := by
  by_cases cap : HasCap (2*p) (4*p) (2*(p+1))
  · left
    apply level (k:=1) hp (by omega) (binary (k:=2) hp (by omega) (by decide) cap)
    exact fun square => first_obstruction hp large (binary (k:=1) hp (by omega) (by decide) square)
  exact Or.inr (level (k:=2) hp (by omega) h cap)

theorem choices22 : exactFormula 22 = 484 ∨ exactFormula 22 = 968 :=
  two_left (p:=11) (by decide) (by decide) period22

theorem choices26 : exactFormula 26 = 676 ∨ exactFormula 26 = 1352 :=
  two_left (p:=13) (by decide) (by decide) period26

#print axioms first_obstruction
#print axioms width14_iff
#print axioms choices22
#print axioms choices26
end Torus.BinaryCases
