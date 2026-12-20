import TorusFiveBinaryIncidence
import TorusFiveBinaryP11
import TorusFiveBinaryH11
import TorusFiveBinaryP13
import TorusFiveBinaryH13

/-! Exact least periods at widths 22 and 26. -/
namespace Torus.BinaryCases
open Geo

theorem no_second {p : ℕ} (hp : p.Prime) (large : 11 ≤ p)
    (vp : Verified (verifyP (p:=p))) (vh : Verified (verifyH (p:=p))) :
    ¬ HasCap (2*p) (4*p) (2*(p+1)) := by
  rintro ⟨f,h⟩
  let D : Board p 2 := ⟨hp,large,f,h⟩
  obtain ⟨P⟩ := D.couple
  exact no_model vp vh P

theorem width22 : exactFormula 22 = 968 :=
  level (p:=11) (k:=2) (by decide) (by decide) period22
    (no_second (by decide) (by decide) verifiedP11 verifiedH11)

theorem width26 : exactFormula 26 = 1352 :=
  level (p:=13) (k:=2) (by decide) (by decide) period26
    (no_second (by decide) (by decide) verifiedP13 verifiedH13)

theorem width22_iff {M : ℕ} : SetPeriod 22 M ↔ 0 < M ∧ 968 ∣ M := by
  rw [period_iff_formula_dvd (by decide : 1 < 22),width22]

theorem width26_iff {M : ℕ} : SetPeriod 26 M ↔ 0 < M ∧ 1352 ∣ M := by
  rw [period_iff_formula_dvd (by decide : 1 < 26),width26]

theorem exceptional {p : ℕ} (small : p=5 ∨ p=7 ∨ p=11 ∨ p=13) :
    exactFormula (2*p) = 2^(if p=5 then 1 else Nat.clog 2 (p+1)-1)*p^2 := by
  rcases small with rfl|rfl|rfl|rfl
  · exact width10
  · exact width14
  · exact width22
  exact width26

#print axioms width10_iff
#print axioms width14_iff
#print axioms width22_iff
#print axioms width26_iff
#print axioms exceptional
end Torus.BinaryCases
