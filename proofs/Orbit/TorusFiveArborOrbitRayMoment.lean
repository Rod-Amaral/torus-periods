import TorusFiveArborOrbitRayArms
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}
variable {I:Type} [Fintype I] {t z u V:I→K} {H:I→I→K}

theorem bar_sum {J:Type} (t:I→K) (V:Finset J) (f:J→I→K):
    bar t (fun i=>∑j∈V,f j i)=∑j∈V,bar t (f j):=by
  simp only [bar,map_sum,Finset.mul_sum]
  exact sum_comm

theorem Kill.poly (P:Kill t u n) (Q:A.natDegree≤n):
    bar t (fun i=>u i*A.eval (t i))=A*bar t u:=by
  conv_lhs=>rw [←sum_C_mul_X_pow_eq A,Polynomial.sum]
  conv_rhs=>lhs;rw [←sum_C_mul_X_pow_eq A,Polynomial.sum]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  rw [bar_sum t A.support (fun j i=>u i*(A.coeff j*t i^j)),sum_mul]
  apply sum_congr rfl
  intro j J
  have B:=P.shift ((le_natDegree_of_ne_zero (mem_support_iff.mp J)).trans Q)
  simp_rw [mul_left_comm (u _) (A.coeff j)]
  rw [bar_const,B,mul_assoc]

def moment (t z u:I→K) (j:ℕ):K[X]:=bar t (fun i=>u i*z i^j)
def Vanish (t z u:I→K) (n r:ℕ):Prop:=∀j<r,Kill t (fun i=>u i*z i^j) n

theorem moment_at (u z:I→K) (i:I) (j:ℕ):
    (moment t z u j).eval (t i)=z i^j*(moment t z u 0).eval (t i):=by
  rw [moment,moment,bar_at,bar_at,pow_zero]
  ring

theorem moment_nz (J:Function.Injective t) (z:I→K) {i:I} (W:u i≠0):
    (moment t z u 0).eval (t i)≠0:=by
  rw [moment,bar_at,pow_zero,mul_one]
  exact mul_ne_zero (arm_nonzero J i) W

theorem Vanish.moment_poly (P:Vanish t z u n r) (Q:A.natDegree≤n) (S:j<r):
    moment t z (fun i=>A.eval (t i)*u i) j=A*moment t z u j:=by
  rw [moment,moment,←(P j S).poly Q]
  congr 1
  funext i; ring

theorem Vanish.recurrence (P:Vanish t z u n (s+d))
    (B:A.natDegree≤n) (Q:∀j<s,(g j).natDegree≤n)
    (E:∀i,A.eval (t i)*z i^s=∑j∈range s,(g j).eval (t i)*z i^j):
    ∀a<d,A*moment t z u (a+s)=∑j∈range s,g j*moment t z u (a+j):=by
  intro a W
  rw [←P.moment_poly B (by omega)]
  have C:∀j∈range s,g j*moment t z u (a+j)=
      bar t (fun i=>(g j).eval (t i)*u i*z i^(a+j)):=by
    intro j J
    have :=mem_range.mp J
    exact (P.moment_poly (Q j this) (by omega)).symm
  rw [sum_congr rfl C,←bar_sum,moment]
  congr 1
  funext i
  have K:∀b:K,∀j:ℕ,b*u i*z i^(a+j)=b*z i^j*(u i*z i^a):=by
    intro b j;rw [pow_add];ring
  simp_rw [K,E,Finset.sum_mul]

end
end Torus.OrbitRay
