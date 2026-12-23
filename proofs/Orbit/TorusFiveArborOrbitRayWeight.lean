import TorusFiveArborOrbitRayFrob
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}


def value (w:ℕ→R):R[X] →ₗ[R] R:=lsum (fun j=> (LinearMap.id (R:=R)).smulRight (w j))

theorem value_mono (w:ℕ→R) (a:R) (j:ℕ):value w (C a*X^j)=a*w j:=by
  simp only [value,lsum_apply,LinearMap.smulRight_apply,LinearMap.id_apply,
    smul_eq_mul,C_mul_X_pow_eq_monomial]
  exact sum_monomial_index _ _ (by simp)

theorem value_pow (w:ℕ→R) (j:ℕ):value w (X^j)=w j:=by
  simpa using value_mono w 1 j

def relation (s:ℕ) (c:ℕ→R):R[X]:=X^s-∑j∈range s,C (c j)*X^j

theorem Follows.multiple (H:Follows s c w) (g:R[X]):value w (g*relation s c)=0:=by
  rw [←sum_C_mul_X_pow_eq g,Polynomial.sum,sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [relation,mul_sub,mul_sum,map_sub,map_sum,mul_assoc,←pow_add,value_mono,
    H i,Finset.mul_sum]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro j _
  rw [mul_mul_mul_comm,←map_mul,←pow_add,value_mono,mul_assoc]

theorem Follows.coeff [Fact p.Prime] [CharP R p] (H:Follows s c w):
    w (s*p) = ∑j∈range s,c j^p*w (j*p):=by
  have K:=H.multiple ((relation s c)^(p-1))
  rw [←pow_succ,Nat.sub_add_cancel (Fact.out:p.Prime).pos,relation,sub_pow_char,
    sum_pow_char,map_sub,map_sum,←pow_mul,value_pow] at K
  simp_rw [mul_pow,←map_pow,←pow_mul,value_mono] at K
  exact sub_eq_zero.mp K

theorem Follows.monic [Fact p.Prime] [CharP R p] [IsDomain R]
    (H:Follows s c w) (N:w 0≠0) {μ:R} (Q:∀a,w (a+p)=μ*w a):
    μ^s=∑j∈range s,c j^p*μ^j:=by
  have K (a:ℕ):w (a*p)=μ^a*w 0:=by
    induction a with
    | zero=>simp
    | succ a ih=>rw [Nat.succ_mul,Q,ih,pow_succ',mul_assoc]
  apply mul_right_cancel₀ N
  rw [←K,H.coeff,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [K,mul_assoc]

end
end Torus.OrbitRay
