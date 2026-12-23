import TorusFiveArborOrbitRayCross
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}
variable {I:Type} [Fintype I] {t z u V:I→K} {H:I→I→K}

def EmptyRow (z u:I→K) (s:ℕ) (H:I→I→K) :=
  ∀a<s,∀i,∑j,u j*z j^a*H i j=0

theorem shift_diff (t:I→K) (i j:I) (r s h:K):
    arm t i*arm t j*C (r*s*((t i-t j)*h))=
    arm t i*core t*C r*C (s*h)-arm t j*core t*C s*C (r*h):=by
  simp only [map_mul,map_sub]
  conv_rhs=>
    lhs
    rw [←arm_shift t j]
  conv_rhs=>
    rhs
    rw [←arm_shift t i]
  ring

theorem empty_sum (t:I→K) (E:EmptyRow z u s H)
    (Q:EmptyRow z u s (fun i j=>H j i)) (A:a<s) (B:b<s):
    ∑i,∑j,arm t i*arm t j*C (u i*z i^a*(u j*z j^b)*((t i-t j)*H i j))=0:=by
  simp_rw [shift_diff,sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm (f:=fun i j=>arm t j*core t*C (u j*z j^b)*C (u i*z i^a*H i j))]
  have Z:∀i,∑j,u j*z j^a*H j i=0:=Q _ A
  simp_rw [←Finset.mul_sum,←map_sum,E b B,Z,map_zero,mul_zero]

theorem vanish_delta (P:Vanish t z u n (s+d)) (L:A.natDegree≤n)
    (N:A≠0) (two:(2:K)≠0)
    (T:∀i j,(A.eval (t i)+A.eval (t j))*(z j-z i)^d=(t i-t j)*H i j)
    (E:EmptyRow z u s H) (Q:EmptyRow z u s (fun i j=>H j i))
    (X:a<s) (Y:b<s):
    delta (cross (moment t z u) (moment t z u)) d a b=0:=by
  have K₁:((2:K[X]))≠0:=by
    have B:=C_ne_zero.mpr two
    rw [map_ofNat] at B
    exact B
  let V:=fun i=>A.eval (t i)*u i
  have J:∀i<s+d,moment t z V i=A*moment t z u i:=fun i I=>P.moment_poly L I
  apply mul_left_cancel₀ (mul_ne_zero K₁ N)
  rw [mul_zero,mul_assoc,two_mul]
  nth_rw 1 [←left_delta J X Y]
  rw [←right_delta J X Y,delta_sum,delta_sum,←sum_add_distrib]
  apply Eq.trans _ (empty_sum t E Q X Y)
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [←mul_add,←map_add,←T i j]
  congr 2
  unfold V
  ring

end
end Torus.OrbitRay
