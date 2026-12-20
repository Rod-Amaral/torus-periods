import TorusFiveBinary10
import TorusFiveBinary14
import TorusFiveBinary22
import TorusFiveBinary26
import TorusFiveBinaryBound

/-! The two-prime formula cannot be extended without qualification to small primes. -/
namespace Torus.BinaryCases

theorem period10 : SetPeriod 10 50 :=
  binary (p:=5) (k:=1) (by decide) (by decide) (by decide) cap10

theorem period14 : SetPeriod 14 196 :=
  binary (p:=7) (k:=2) (by decide) (by decide) (by decide) cap14

theorem period22 : SetPeriod 22 968 :=
  binary (p:=11) (k:=3) (by decide) (by decide) (by decide) cap22

theorem period26 : SetPeriod 26 1352 :=
  binary (p:=13) (k:=3) (by decide) (by decide) (by decide) cap26

theorem width10 : exactFormula 10 = 50 := by
  obtain ⟨le,small⟩ := all_widths 10 (by decide)
  refine Nat.dvd_antisymm (small _ period10) ?_
  have h := period_square (by decide : 1 < 10) le.1
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    (show 2*50 ∣ 2*exactFormula 10 from h)

theorem width10_iff {M : ℕ} : SetPeriod 10 M ↔ 0 < M ∧ 50 ∣ M := by
  rw [period_iff_formula_dvd (by decide : 1 < 10),width10]

theorem smaller {p : ℕ} (smallp : p=5 ∨ p=7 ∨ p=11 ∨ p=13) :
    exactFormula (2*p) < 2^(Nat.clog 2 (p+1))*p^2 := by
  rcases smallp with rfl|rfl|rfl|rfl
  · change exactFormula 10 < _
    rw [width10]
    decide
  · exact lt_of_le_of_lt (Nat.le_of_dvd period14.1 ((all_widths 14 (by decide)).2 _ period14))
      (by decide)
  · exact lt_of_le_of_lt (Nat.le_of_dvd period22.1 ((all_widths 22 (by decide)).2 _ period22))
      (by decide)
  exact lt_of_le_of_lt (Nat.le_of_dvd period26.1 ((all_widths 26 (by decide)).2 _ period26))
    (by decide)

#print axioms width10_iff
#print axioms smaller
end Torus.BinaryCases
