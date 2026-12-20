import TorusPrimeCubes

/-! Any full cap at prime-power width already carries an optimal one-digit label. -/
namespace Torus

/-- Two integer vectors with zero determinant are multiples of a common vector. -/
theorem Digits.Flat.line {m n : ℕ} {A B C : Point}
    (h : Digits.Flat m n A B C) : Line m n A B C := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩ := h
  by_cases hn : X.gcd Z = 0
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp hn
    exact ⟨Y,W,0,1,by simpa using hx.symm,by simpa using hy.symm,
      by simpa using hz.symm,by simpa using hw.symm⟩
  let g : ℤ := X.gcd Z
  have ng : g ≠ 0 := Int.natCast_ne_zero.mpr hn
  obtain ⟨i,hi⟩ := Int.gcd_dvd_left X Z
  obtain ⟨j,hj⟩ := Int.gcd_dvd_right X Z
  let r := Int.gcdA X Z
  let s := Int.gcdB X Z
  have d : X*r+Z*s = g := (Int.gcd_eq_gcd_ab X Z).symm
  have a : Y = i*(r*Y+s*W) := by
    apply mul_left_cancel₀ ng
    rw [← mul_assoc g,← hi]
    linear_combination -Y*d - s*e
  have b : W = j*(r*Y+s*W) := by
    apply mul_left_cancel₀ ng
    rw [← mul_assoc g,← hj]
    linear_combination -W*d + r*e
  refine ⟨i,j,g,r*Y+s*W,?_,?_,?_,?_⟩
  · rw [mul_comm i]; change B.1-A.1 ≡ (X.gcd Z:ℤ)*i [ZMOD m]; rw [← hi]; exact hx.symm
  · exact hy.symm.trans (by rw [← a])
  · rw [mul_comm j]; change C.1-A.1 ≡ (X.gcd Z:ℤ)*j [ZMOD m]; rw [← hj]; exact hz.symm
  · exact hw.symm.trans (by rw [← b])

namespace Transfer
open Digits

variable {p a b k t : ℕ} [Fact p.Prime] {f : Fin (2*p^a) → Point}

def tag (p k : ℕ) (Q : Point) (i : ℕ) : Point := (Q.1,i+(p:ℤ)^k*Q.2)

theorem one_label {A B C : Point} {i : ℕ}
    (h : Flat ((p:ℤ)^a) ((p:ℤ)^(b+k)) (tag p k A i) (tag p k B i) (tag p k C i)) :
    Line (p^a) (p^b) A B C := by
  apply Flat.line
  rw [Int.natCast_pow,Int.natCast_pow]
  rw [add_comm b,pow_add,← one_mul ((p:ℤ)^a)] at h
  apply shrink one_ne_zero (pow_ne_zero k (Cube.nz p)) h <;> simp [tag,mul_sub]

theorem two_labels (hab : a ≤ b) (ha : 0 < a) {A B C : Point} {i j : ℕ}
    (hi : i < p^(k+1)) (hj : j < p^(k+1)) (ij : i ≠ j)
    (dx : ¬ (p:ℤ)^a ∣ B.1-A.1) (dy : (p:ℤ) ∣ C.2-A.2)
    (lip : ∀ l < a, (p:ℤ)^l ∣ B.1-A.1 → (p:ℤ)^(l+1) ∣ B.2-A.2) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^(b+k)) (tag p k A i) (tag p k B i) (tag p k C j) := by
  apply exclude (s:=0) (T:=k+1) (Tree.prime p) (by omega) (by omega)
  · simp
  · exact dx
  · intro h
    have d : (p:ℤ)^(k+1) ∣ (p:ℤ)^k*(C.2-A.2) := by
      rw [pow_succ]
      exact mul_dvd_mul_left _ dy
    have q : (p:ℤ)^(k+1) ∣ (j:ℤ)-i := by
      convert dvd_sub h d using 1
      simp only [tag]; ring
    exact ij ((mod_nat.mp q).eq_of_lt_of_lt hi hj)
  · intro l _ hl d
    refine ⟨by omega,?_⟩
    simp only [tag,add_sub_add_left_eq_sub,←mul_sub]
    rw [show l+(k+1)=k+(l+1) by omega,pow_add]
    exact mul_dvd_mul_left _ (lip l hl d)

end Transfer
end Torus
