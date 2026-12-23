import TorusFiveArborOrbitRayRatio
import Mathlib.Algebra.Polynomial.Derivative
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable {K:Type} [Field K] {A B D M:K[X]} {f g:ℕ→K[X]}

theorem stationary [CharP K p] (S:s<p)
    (W:M^s=∑j∈range s,f j*M^j) (Q:∀j<s,derivative (f j)=0):
    derivative M=0:=by
  induction s generalizing f with
  | zero=>simp at W
  | succ s ih=>
    by_contra D
    have X:(s+1:K)≠0:=by
      rw [←Nat.cast_add_one,ne_eq,CharP.cast_eq_zero_iff K p]
      exact fun P=>S.not_ge (Nat.le_of_dvd (by omega) P)
    let g (j:ℕ):=C (s+1:K)⁻¹*f (j+1)*C (j+1:K)
    have E:=congrArg (derivative (R:=K)) W
    rw [derivative_pow,derivative_sum,sum_range_succ',pow_zero,mul_one,Q 0 (by omega),
      add_zero,Nat.add_sub_cancel,Nat.cast_add_one] at E
    apply D
    apply ih (by omega) (f:=g)
    · apply mul_right_cancel₀ D
      apply mul_left_cancel₀ (show C ((s:K)+1)≠0 from C_ne_zero.mpr X)
      rw [←mul_assoc,E,sum_mul,Finset.mul_sum]
      apply sum_congr rfl
      intro j J
      have P:=mem_range.mp J
      rw [derivative_mul,Q _ (by omega),zero_mul,zero_add,derivative_pow,
        Nat.add_sub_cancel,Nat.cast_add_one]
      unfold g
      have L:C ((s:K)+1)*C (s+1:K)⁻¹=1:=by rw [←map_mul,mul_inv_cancel₀ X,map_one]
      linear_combination -(f (j+1)*C (j+1:K)*M^j*derivative M)*L
    intro j J
    simp [g,derivative_mul,Q _ (show j+1<s+1 by omega)]

theorem inseparable [CharP K p] (S:s<p)
    (W:M^s=∑j∈range s,f j^p*M^j):
    derivative M=0:=by
  apply stationary S W
  intro j _
  rw [derivative_pow,CharP.cast_eq_zero,map_zero,zero_mul,zero_mul]


theorem power_curve [Fact p.Prime] {M:(ZMod p)[X]} {f:ℕ→(ZMod p)[X]}
    (P:0<s) (S:s<p) (W:M^s=∑j∈range s,f j^p*M^j)
    (Q:∀j<s,(f j).natDegree≤n*(s-j)):
    ∃V:(ZMod p)[X],V.natDegree≤n ∧ ∀x:ZMod p,V.eval x=M.eval x:=by
  have E:=(Fact.out:p.Prime).pos
  have L:=power_bound P W Q
  have K:=expand_contract p (inseparable S W) E.ne'
  refine ⟨contract p M,?_,?_⟩
  · rw [←K,natDegree_expand,mul_comm p] at L
    exact Nat.le_of_mul_le_mul_right L E
  intro x
  have C:=congrArg (eval x) K
  rwa [expand_eval,ZMod.pow_card] at C

end
end Torus.OrbitRay
