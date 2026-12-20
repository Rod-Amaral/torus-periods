import TorusFiveCurve

/-! Seven base lines suffice to exclude the normalized quadratic pattern. -/
namespace Torus.Five.Balanced.Curve
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ}

def factor (s h v : ℤ) := (v:K)*s*rate h

theorem coeff (F : Curve) (s i h v : ℤ) : F.acc s i h v = factor s h v * F.radius i := by
  unfold acc factor step
  push_cast
  ring

theorem triple {t u v w x y z : K} (h : clear t (u*x) (v*y) (w*z))
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (uv : u^2=v^2) (uw : u^2=w^2) :
    t=0 ∧ x^2=y^2 ∧ x^2=z^2 := by
  obtain ⟨e,f,g⟩ := h.triple (mul_ne_zero hu nx) (mul_ne_zero hv ny) (mul_ne_zero hw nz)
  rw [mul_pow,mul_pow,← uv] at f
  rw [mul_pow,mul_pow,← uw] at g
  exact ⟨e,mul_left_cancel₀ (pow_ne_zero _ hu) f,mul_left_cancel₀ (pow_ne_zero _ hu) g⟩

theorem double {t u v w x y z : K} (h : clear t (u*x) (v*y) (w*z))
    (ny : y ≠ 0) (nz : z ≠ 0)
    (hu : u = 0) (hv : v ≠ 0) (hw : w ≠ 0) (ne : v^2 ≠ w^2) (same : y^2=z^2) : t=0 := by
  rw [hu,zero_mul] at h
  apply h.two (mul_ne_zero hv ny) (mul_ne_zero hw nz)
  rw [mul_pow,mul_pow,← same]
  exact fun E => ne (mul_right_cancel₀ (pow_ne_zero _ ny) E)

set_option maxHeartbeats 1600000 in
theorem no_curve (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0) (F : Curve)
    (pr : F.present T d a b t) : False := by
  have h5 := F.test ht small bn pr (s:=1) (c:=4) (i:=2) (j:=3) (k:=4)
    (l:=2) (m:=(-2)) (n:=2) (p:=0) (q:=0) (r:=2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h5
  have h6 := F.test ht small bn pr (s:=2) (c:=0) (i:=0) (j:=3) (k:=4)
    (l:=0) (m:=2) (n:=2) (p:=0) (q:=1) (r:=2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h6
  have h8 := F.test ht small bn pr (s:=2) (c:=1) (i:=1) (j:=3) (k:=4)
    (l:=2) (m:=(-2)) (n:=(-2)) (p:=0) (q:=0) (r:=1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h8
  have h9 := F.test ht small bn pr (s:=2) (c:=2) (i:=0) (j:=1) (k:=2)
    (l:=2) (m:=(-2)) (n:=2) (p:=0) (q:=(-1)) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h9
  have h12 := F.test ht small bn pr (s:=3) (c:=0) (i:=0) (j:=1) (k:=2)
    (l:=0) (m:=2) (n:=2) (p:=0) (q:=0) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h12
  have h15 := F.test ht small bn pr (s:=3) (c:=2) (i:=0) (j:=3) (k:=4)
    (l:=2) (m:=2) (n:=(-2)) (p:=0) (q:=0) (r:=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold onBase height;decide) (by unfold onBase height;decide) (by unfold onBase height;decide)
  rw [coeff,coeff,coeff] at h15
  have h18 := F.test ht small bn pr (s:=4) (c:=0) (i:=0) (j:=1) (k:=3)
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

#print axioms no_curve
end Torus.Five.Balanced.Curve
