import TorusFiveEightRectIndex
import TorusFiveEightRectExclude
import TorusFiveTwentyFourConditional

/-! The exact least period at width 24. -/
namespace Torus.Rectangle8

theorem upper16 : tau 8 16 ≤ 11 := by
  by_contra! h
  obtain ⟨f,cap⟩ := tau_spec (by decide : 0<8) (by decide : 0<16)
  let e : I → Fin (tau 8 16) := Fin.castLE h
  have inj : Function.Injective e := fun _ _ he => Fin.ext (congrArg (fun i : Fin (tau 8 16) => i.val) he)
  let T : Board := ⟨fun i => f (e i),
    fun _ _ _ a b c => cap _ _ _ (inj.ne a) (inj.ne b) (inj.ne c)⟩
  obtain ⟨C,i,j,m,or,h⟩ := normalize T
  obtain ⟨w,F⟩ := h.fan
  rcases or with rfl|rfl
  · exact F.no_one
  exact F.no_two

#print axioms upper16
end Torus.Rectangle8

namespace Torus.TwentyFour

theorem width24 : exactFormula 24 = 1728 :=
  conditional24 Eight.upper8 Rectangle8.upper16

theorem width24_iff {M : ℕ} : SetPeriod 24 M ↔ 0 < M ∧ 1728 ∣ M :=
  conditional24_iff Eight.upper8 Rectangle8.upper16

#print axioms width24
#print axioms width24_iff
end Torus.TwentyFour
