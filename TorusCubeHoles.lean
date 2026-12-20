import TorusCubeField

/-! Arrange three missing slopes by an affine transformation. -/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def Holes (e t : F) : Prop := ∃ v k : F, k ≠ 0 ∧ IsSquare (v^2-e) ∧
  IsSquare ((v+k*t)^2-e) ∧ IsSquare ((v+k*(t-1))^2-e)

theorem large_holes (hp : 7 ≤ p) (e : F) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ Holes e c := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := three_missing hp e
  have aux (a b : F) (ha : IsSquare (a^2-e)) (hb : IsSquare (b^2-e))
      (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) (hn : 2*b ≠ x+a) :
      ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ Holes e c := by
    have d := sub_ne_zero.mpr hab
    refine ⟨(a-x)/(a-b),div_ne_zero (sub_ne_zero.mpr hxa.symm) d,?_,?_,x,a-b,d,hx,?_,?_⟩
    · intro he
      apply hxb
      linear_combination - (div_eq_iff d).mp he
    · intro he
      apply hn
      linear_combination (div_eq_iff d).mp he
    · rwa [mul_div_cancel₀ _ d,add_sub_cancel]
    · rw [mul_sub,mul_div_cancel₀ _ d,mul_one,show x+(a-x-(a-b))=b by ring]
      exact hb
  by_cases hn : 2*z = x+y
  · apply aux z y hz hy hxz hxy hyz.symm
    intro he
    have h3 : (3:F) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using small_ne 3 (by decide) (by omega : 3 < p)
    exact (mul_ne_zero h3 (sub_ne_zero.mpr hyz)) (by linear_combination he - hn)
  exact aux y z hy hz hxy hxz hyz hn

theorem conic_ratio (hp : 7 ≤ p) {l : F} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    ∃ x y : F, x^2-1 ≠ 0 ∧ x^2-1 = l*(y^2-1) := by
  have h2 := two hp
  have hu : ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ l*u ≠ 1 ∧ 1-l*u^2 ≠ 0 := by
    by_cases h : l = -1
    · subst l
      have h3 : (3:F) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using small_ne 3 (by decide) (by omega : 3 < p)
      have h5 : (5:F) ≠ 0 := by
        simpa only [Nat.cast_ofNat] using small_ne 5 (by decide) (by omega : 5 < p)
      exact ⟨2,h2,fun e => one_ne_zero (α:=F) (by linear_combination e),
        fun e => h3 (by linear_combination -e),fun e => h5 (by linear_combination e)⟩
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun e => h2 (by linear_combination -e),?_,?_⟩
    · intro e; exact h (by linear_combination -e)
    · intro e; exact h1 (by linear_combination -e)
  obtain ⟨u,uz,uo,lu,den⟩ := hu
  let t := 2*(l*u-1)/(1-l*u^2)
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero h2 (sub_ne_zero.mpr lu)) den
  have ht' : t+2 ≠ 0 := by
    rw [show t+2 = 2*l*u*(1-u)/(1-l*u^2) by dsimp [t]; field_simp; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h0) uz)
      (sub_ne_zero.mpr uo.symm)) den
  refine ⟨1+t,1+u*t,?_,?_⟩
  · rw [show (1+t)^2-1 = t*(t+2) by ring]
    exact mul_ne_zero ht ht'
  · have eq : t*(1-l*u^2) = 2*(l*u-1) := div_mul_cancel₀ _ den
    linear_combination t * eq

theorem small_holes (hp : 7 ≤ p) {t : F} (h0 : t ≠ 0) (h1 : t ≠ 1) : Holes 1 t := by
  have l0 : (t-1)/t ≠ 0 := div_ne_zero (sub_ne_zero.mpr h1) h0
  have l1 : (t-1)/t ≠ 1 := fun e => one_ne_zero (α:=F)
    (by linear_combination - (div_eq_iff h0).mp e)
  obtain ⟨x,y,hx,eq⟩ := conic_ratio hp l0 l1
  let k := 2/(x^2-1)/t
  have hk : k ≠ 0 := div_ne_zero (div_ne_zero (two hp) hx) h0
  refine ⟨1,k,hk,by simp,?_,?_⟩
  · refine (isSquare_iff_exists_sq _).mpr ⟨k*t*x,?_⟩
    have hkt : k*t*(x^2-1)=2 := by dsimp [k]; field_simp
    linear_combination -k*t*hkt
  · refine (isSquare_iff_exists_sq _).mpr ⟨k*(t-1)*y,?_⟩
    have hkt : k*(t-1)*(y^2-1)=2 := by
      rw [show k*(t-1)*(y^2-1)=k*t*((t-1)/t*(y^2-1)) by field_simp,← eq]
      dsimp [k]; field_simp
    linear_combination -k*(t-1)*hkt

end Torus.Cube
