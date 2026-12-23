import TorusFiveBinaryChoices
import TorusFiveBinary216
import TorusFiveTwentyFourSizes

namespace Torus.BinaryLift
open BinaryCases.Six

theorem restricted48 : exactFormula 48 = 6912 ↔
    tau 48 432=3*tau 16 16 ∧ tau 48 864=3*tau 16 32 ∧ tau 48 1728=3*tau 16 64 := by
  rw [classify48]
  constructor
  · intro h
    have test (s : ℕ) (d : s∣128) := h s (by
      rw [period16]
      exact Nat.mem_divisors.mpr ⟨d,by decide⟩)
    exact ⟨test 16 (by decide),test 32 (by decide),test 64 (by decide)⟩
  rintro ⟨x,y,z⟩ s hs
  rw [period16] at hs
  have div : s ∣ 2^7 := (Nat.mem_divisors.mp hs).1
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  subst s
  by_cases sm : i≤2
  · have pos : 0<2^i := by positivity
    apply Transfer.product 16 (2^i) 1 2 1 (by decide) (by decide) pos _ _ base3
    · exact (show Nat.Coprime 16 3 by decide).mul_left ((show Nat.Coprime 2 3 by decide).pow_left i)
    rw [transpose_tau (by decide) pos]
    have w := tau_bound (2^i) 16
    have u : 2^i≤4 := Nat.pow_le_pow_right (by decide : 0<2) sm
    norm_num
    omega
  rcases (show i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with rfl|rfl|rfl|rfl|rfl
  · refine le_antisymm (amplify_bound (p:=3) (by decide) (by decide : 0<16)
      (by decide : 0<2^3) (by decide) 1 3) ?_
    have sm8 : tau 16 8=11 := (transpose_tau (by decide) (by decide)).trans TwentyFour.small_sizes.1
    exact (Nat.mul_le_mul_left 3 sm8.le).trans (le_tau (by decide) cap216)
  · exact x
  · exact y
  · exact z
  refine le_antisymm (amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<2^7) (by decide) 1 3) ?_
  exact (Nat.mul_le_mul_left 3 (tau_bound 16 128)).trans (le_tau (by decide) cap3456)

theorem sizes : tau 48 1152 < 96 ∧ tau 48 2304=96 ∧ tau 48 3456=96 ∧ tau 48 216=33 := by
  refine ⟨?_,full 4 (by decide),le_antisymm (tau_bound _ _) (le_tau (by decide) cap3456),
    le_antisymm ?_ (le_tau (by decide) cap216)⟩
  · by_contra! h
    have e : tau 48 1152=96 := le_antisymm (tau_bound 48 1152) h
    exact BinaryThree.Test16.no1152 (e ▸ tau_spec (by decide) (by decide))
  have sm8 : tau 16 8=11 := (transpose_tau (by decide) (by decide)).trans TwentyFour.small_sizes.1
  exact (amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<2^3) (by decide) 1 3).trans (Nat.mul_le_mul_left 3 sm8.le)

#print axioms restricted48
#print axioms sizes
end Torus.BinaryLift
