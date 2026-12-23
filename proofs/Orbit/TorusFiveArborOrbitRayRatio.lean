import TorusFiveArborOrbitRayWeight
import Mathlib.RingTheory.EuclideanDomain
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}

theorem denominator (H:∀n:ℕ,B^n∣D) (L:D≠0):IsUnit B:=by
  have E:=natDegree_le_of_dvd (H (D.natDegree+1)) L
  rw [natDegree_pow] at E
  have W:B.natDegree=0:=by
    by_contra! R
    have :=Nat.le_mul_of_pos_right (D.natDegree+1) (show 0<B.natDegree by omega)
    omega
  have K:B≠0:=by
    rintro rfl
    have :=H 1
    simp [L] at this
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree K,W,Nat.cast_zero]

theorem polynomial_ratio (N:f 0≠0) (Q:∀a,f 0*f (a+p)=f p*f a):
    ∃μ:K[X],∀a,f (a+p)=μ*f a:=by
  let G:=GCDMonoid.gcd (f p) (f 0)
  let A:=f p/G
  let B:=f 0/G
  have C:IsCoprime A B:=isCoprime_div_gcd_div_gcd N
  have M:G≠0:=gcd_ne_zero_of_right N
  have T:G*B=f 0:=EuclideanDomain.mul_div_cancel' M (gcd_dvd_right _ _)
  have S:G*A=f p:=EuclideanDomain.mul_div_cancel' M (gcd_dvd_left _ _)
  have H (a:ℕ):B*f (a+p)=A*f a:=by
    apply mul_left_cancel₀ M
    rw [←mul_assoc,T,←mul_assoc,S,Q]
  have V (a:ℕ):B^a*f (a*p)=A^a*f 0:=by
    induction a with
    | zero=>simp
    | succ a ih=>
      rw [Nat.succ_mul,pow_succ,pow_succ',mul_assoc,H,mul_left_comm,ih,mul_assoc]
  have R:∀a:ℕ,B^a∣f 0:=by
    intro a
    apply (show IsCoprime (B^a) (A^a) from C.symm.pow).dvd_of_dvd_mul_left
    exact ⟨_,(V a).symm⟩
  obtain ⟨μ,E⟩:=((denominator R N).dvd:B∣A)
  refine ⟨μ,fun a=>?_⟩
  apply mul_left_cancel₀ (right_div_gcd_ne_zero (p:=f p) N)
  change B*_ = B*_
  rw [H,E,mul_assoc]


theorem power_bound (H:0<s) (W:M^s=∑j∈range s,f j^p*M^j)
    (Q:∀j<s,(f j).natDegree≤n*(s-j)):
    M.natDegree≤p*n:=by
  by_contra! R
  have K (j:ℕ) (J:j∈range s):(f j^p*M^j).natDegree < s*M.natDegree:=by
    obtain J:=mem_range.mp J
    have V:=Nat.mul_lt_mul_of_pos_right R (show 0<s-j by omega)
    have Y:=Nat.mul_le_mul_left p (Q _ J)
    rw [←mul_assoc] at Y
    have P: M.natDegree*(s-j)+j*M.natDegree=s*M.natDegree:=by
      rw [mul_comm M.natDegree,←add_mul,Nat.sub_add_cancel J.le]
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_pow,natDegree_pow]
    omega
  have T:=natDegree_sum_le_of_forall_le (range s) (fun j=>f j^p*M^j)
    (n:=s*M.natDegree-1) (fun j J=>Nat.le_sub_one_of_lt (K j J))
  rw [←W,natDegree_pow] at T
  have :=Nat.mul_pos H (show 0<M.natDegree by omega)
  omega

end
end Torus.OrbitRay
