import TorusFiveArborOrbitRayThreshold
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

abbrev Plane (K:Type) [CommSemiring K]:=MvPolynomial Bool K
abbrev Power:=Bool →₀ ℕ
variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}
def wt (u:Power):=u.sum fun _ e=>e

theorem wt_def (u:Power):wt u=u true + u false:=by
  rw [wt,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_bool]

theorem wt_add (u v:Power):wt (u+v)=wt u+wt v:=by
  simp only [wt_def,add_apply]
  omega

structure Peak (F:Plane K) (u:Power):Prop where
  mem:u∈F.support
  top:wt u=F.totalDegree
  first:∀v∈F.support,wt v=F.totalDegree→v true≤u true

theorem take_peak (h:F≠0):∃u,Peak F u:=by
  obtain ⟨v,hv,top⟩:=exists_mem_eq_sup F.support (support_nonempty.mpr h) wt
  let V:=F.support.filter fun u=>wt u=F.totalDegree
  have B:v∈V:=mem_filter.mpr ⟨hv,top.symm⟩
  obtain ⟨u,hu,E⟩:=exists_max_image V (fun w=>w true) ⟨v,B⟩
  exact ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,
    fun x hx X=>E x (mem_filter.mpr ⟨hx,X⟩)⟩

theorem Peak.only (U:Peak F u) (V:Peak G v) {a b:Power}
    (A:a∈F.support) (B:b∈G.support) (E:a+b=u+v):a=u ∧ b=v:=by
  have P₁:wt a≤F.totalDegree:=le_totalDegree A
  have P₂:wt b≤G.totalDegree:=le_totalDegree B
  have L:=congrArg wt E
  rw [wt_add,wt_add,U.top,V.top] at L
  have J:=U.first a A (by omega)
  have D:=V.first b B (by omega)
  have S:=DFunLike.congr_fun E true
  simp only [add_apply] at S
  have A₁:wt a=wt u:=by rw [U.top];omega
  rw [wt_def,wt_def] at A₁
  have E₁:a=u:=by ext i;cases i<;>omega
  rw [E₁] at E
  exact ⟨E₁,add_left_cancel E⟩

theorem deg_mul (A:F≠0) (B:G≠0):(F*G).totalDegree=F.totalDegree+G.totalDegree:=by
  obtain ⟨u,U⟩:=take_peak A
  obtain ⟨v,V⟩:=take_peak B
  have W:u+v∈(F*G).support:=by
    rw [mem_support_iff,coeff_mul,sum_eq_single_of_mem (u,v) (mem_antidiagonal.mpr rfl)]
    · exact mul_ne_zero (mem_support_iff.mp U.mem) (mem_support_iff.mp V.mem)
    rintro ⟨a,b⟩ h ne
    by_contra g
    obtain ⟨a₁,b₁⟩:=U.only V (mem_support_iff.mpr (left_ne_zero_of_mul g))
      (mem_support_iff.mpr (right_ne_zero_of_mul g)) (mem_antidiagonal.mp h)
    exact ne (Prod.ext a₁ b₁)
  have Y:wt (u+v)≤(F*G).totalDegree:=le_totalDegree W
  rw [wt_add,U.top,V.top] at Y
  exact le_antisymm (totalDegree_mul ..) Y

theorem deg_dvd (B:G≠0) (dv:F∣G):F.totalDegree≤G.totalDegree:=by
  obtain ⟨H,rfl⟩:=dv
  rw [deg_mul (left_ne_zero_of_mul B) (right_ne_zero_of_mul B)]
  exact Nat.le_add_right _ _

end
end Torus.OrbitRay.Jet
