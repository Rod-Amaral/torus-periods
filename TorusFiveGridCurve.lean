import TorusFiveGrid

/-! The seven-line quadratic obstruction, now using only the condition
    that projected points have no inclined triple modulo 25. -/
namespace Torus.Five.Profile.Safe
open Torus.Five.Balanced Torus.Five.Balanced.Curve
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {M : Grid}

def curved (M : Grid) (F : Curve) :=
  ∀ i, 0 ≤ i → i < 5 → ∀ h, height h → ∀ r : ℤ, r=1 ∨ r= -1 →
    M (i+5*(F.center i + r*F.step i h)) (i^2+h+5*F.W i h)

theorem lifted (F : Curve) (pr : curved M F) {s c i h e : ℤ} (on : onBase s c i h e)
    {r : ℤ} (hr : r = 1 ∨ r = -1) :
    M (i+5*(F.center i + r*F.step i h)) (c+s*i+5*(F.W i h+e)) := by
  obtain ⟨lo,hi,ok,eq⟩ := on
  rw [show c+s*i+5*(F.W i h+e) = i^2+h+5*F.W i h by linear_combination -eq]
  exact pr i lo hi h ok r hr

theorem line_test (ht : Safe M) (F : Curve) (pr : curved M F)
    {s c i j k l m n p q r : ℤ} (sn : (s:K) ≠ 0)
    (ij : (i:K) ≠ j) (ik : (i:K) ≠ k) (jk : (j:K) ≠ k)
    (A : onBase s c i l p) (B : onBase s c j m q) (C : onBase s c k n r) :
    clear (((j:K)-k)*F.off s i l p + ((k:K)-i)*F.off s j m q + ((i:K)-j)*F.off s k n r)
      (F.acc s i l (j-k)) (F.acc s j m (k-i)) (F.acc s k n (i-j)) := by
  intro u v w hu hv hw eq
  apply ht.projected sn ij ik jk (lifted F pr A hu) (lifted F pr B hv) (lifted F pr C hw)
  unfold off acc at eq
  push_cast at eq ⊢
  linear_combination eq

set_option maxHeartbeats 1600000 in
theorem no_parabola (ht : Safe M) (F : Curve) (pr : curved M F) : False := by
  have h5 := ht.line_test F pr (s:=1) (c:=4) (i:=2) (j:=3) (k:=4)
    (l:=2) (m:=(-2)) (n:=2) (p:=0) (q:=0) (r:=2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h5
  have h6 := ht.line_test F pr (s:=2) (c:=0) (i:=0) (j:=3) (k:=4)
    (l:=0) (m:=2) (n:=2) (p:=0) (q:=1) (r:=2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h6
  have h8 := ht.line_test F pr (s:=2) (c:=1) (i:=1) (j:=3) (k:=4)
    (l:=2) (m:=(-2)) (n:=(-2)) (p:=0) (q:=0) (r:=1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h8
  have h9 := ht.line_test F pr (s:=2) (c:=2) (i:=0) (j:=1) (k:=2)
    (l:=2) (m:=(-2)) (n:=2) (p:=0) (q:=(-1)) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h9
  have h12 := ht.line_test F pr (s:=3) (c:=0) (i:=0) (j:=1) (k:=2)
    (l:=0) (m:=2) (n:=2) (p:=0) (q:=0) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h12
  have h15 := ht.line_test F pr (s:=3) (c:=2) (i:=0) (j:=3) (k:=4)
    (l:=2) (m:=2) (n:=(-2)) (p:=0) (q:=0) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h15
  have h18 := ht.line_test F pr (s:=4) (c:=0) (i:=0) (j:=1) (k:=3)
    (l:=0) (m:=(-2)) (n:=(-2)) (p:=0) (q:=(-1)) (r:=(-1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h18
  obtain ⟨z5,e23,e24⟩ := triple h5 (F.nz _) (F.nz _) (F.nz _) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨z8,e13,_⟩ := triple h8 (F.nz _) (F.nz _) (F.nz _) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨z9,_,_⟩ := triple h9 (F.nz _) (F.nz _) (F.nz _) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨z15,_,_⟩ := triple h15 (F.nz _) (F.nz _) (F.nz _) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have z6 := double h6 (F.nz _) (F.nz _) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (e23.symm.trans e24)
  have z12 := double h12 (F.nz _) (F.nz _) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (e13.trans e23.symm)
  have z18 := double h18 (F.nz _) (F.nz _) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) e13
  unfold off at z5 z6 z8 z9 z12 z15 z18
  push_cast at z5 z6 z8 z9 z12 z15 z18
  have five : (5:K) = 0 := by decide
  apply one_ne_zero (α:=K)
  linear_combination z5 - 2*z6 + 2*z8 - 2*z9 + z12 + 2*z15 - 2*z18 -
    (1+2*(F.W 3 (-2) : K)-6*(F.center 3 : K)+(F.W 4 2 : K)+3*(F.center 4 : K)+(F.W 0 0 : K)-3*(F.center 0 : K)+
      6*(F.center 1 : K)-2*(F.W 4 (-2) : K)-2*(F.W 1 (-2) : K):K)*five

#print axioms no_parabola
end Torus.Five.Profile.Safe
