import TorusFiveTwentyFourExact

namespace Torus.TwentyFour

theorem small_sizes : tau 8 16 = 11 ∧ tau 24 432 = 33 := by
  have up : tau 24 432 ≤ 3 * tau 8 16 :=
    amplify_bound (p:=3) (by decide) (by decide : 0<8) (by decide : 0<2^4) (by decide) 1 3
  have lo : 33 ≤ tau 24 432 := le_tau (by decide) cap432
  have sm := Rectangle8.upper16
  omega

theorem full_sizes : tau 24 288 < 48 ∧ tau 24 576 = 48 ∧ tau 24 864 = 48 := by
  refine ⟨?_, le_antisymm (tau_bound _ _) (le_tau (by decide) cap576),
    le_antisymm (tau_bound _ _) (le_tau (by decide) cap864)⟩
  by_contra! h
  have eq : tau 24 288 = 48 := le_antisymm (tau_bound _ _) h
  exact no288 (eq ▸ tau_spec (by decide) (by decide))

#print axioms small_sizes
#print axioms full_sizes
end Torus.TwentyFour
