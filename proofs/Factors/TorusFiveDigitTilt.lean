import TorusFiveDigitCut
namespace Torus.TwoRows
open Finset
open scoped Classical
variable {p b d h : ℕ} [Fact p.Prime] {I : Type} {f : I → Point} {A B C : Point}
local notation "F" => ZMod p

theorem tilt_y (t:ZMod p)
    (u:(B.1:F)-A.1 = t*((B.2:F)-(A.2:F)))
    (v:(C.1:F)-A.1 = t*((C.2:F)-A.2)) : Line p b A B C := by
  refine ⟨B.2-A.2,C.2-A.2,t.val,1,?_,by simp,?_,by simp⟩
  · rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_sub,Int.cast_sub,
      Int.cast_natCast,ZMod.natCast_zmod_val,u,mul_comm]
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_sub,Int.cast_sub,
    Int.cast_natCast,ZMod.natCast_zmod_val,v,mul_comm]

theorem det_test (mix:(B.2:F)≠A.2 ∨ (C.2:F)≠A.2)
    (eq:det (xy p A) (xy p B) (xy p C)=0) : Line p b A B C := by
  unfold det xy at eq
  dsimp at eq
  rcases mix with ne|ne
  · have z := sub_ne_zero.mpr ne
    apply tilt_y (((B.1:F)-(A.1:F))/((B.2:F)-(A.2:F)))
    · rw [div_mul_cancel₀ _ z]
    rw [div_mul_eq_mul_div,eq_div_iff z]
    linear_combination -eq
  have z := sub_ne_zero.mpr ne
  apply tilt_y (((C.1:F)-(A.1:F))/((C.2:F)-(A.2:F)))
  · rw [div_mul_eq_mul_div,eq_div_iff z]
    linear_combination eq
  rw [div_mul_cancel₀ _ z]

def separates (p b:ℕ) (A B C:Point) : Prop :=
  ∃ k:ℕ, k<b ∧ B.2≡A.2 [ZMOD (p^k:ℕ)] ∧ C.2≡A.2 [ZMOD (p^k:ℕ)] ∧
    det (xy p (cut (p^k) A)) (xy p (cut (p^k) B)) (xy p (cut (p^k) C)) ≠ 0

#print axioms det_test
end Torus.TwoRows
