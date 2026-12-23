import TorusFiveDuoMask
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}
local notation "P" => Polynomial (ZMod p)

variable {Q R U H:Polynomial (ZMod p)}
def cross (S:Finset F) (m:ℕ) (Q R:P) :=
  mask S*C (↑m:F)*(derivative Q*R-derivative R*Q)

theorem power (Q:P) (m:ℕ) (x:F) :
    eval x (derivative (Q^m))*eval x Q=(↑m:F)*eval x Q^m*eval x (derivative Q):=by
  cases m with
  | zero=>simp
  | succ m=>
    rw [derivative_pow,Nat.add_sub_cancel]
    simp only [eval_mul,eval_C,eval_pow,pow_succ]
    ring

theorem relate (e:mask S*(Q^m-R^m)=(X^p-X)*H) {c:F}
    (a:eval x Q^m=c) (b:eval x R^m=c) :
    c*eval x (cross S m Q R) + eval x (H*Q*R)=0:=by
  have v:=congrArg (fun G:P=>eval x (derivative G)) e
  rw [derivative_mul,derivative_mul (f:=X^p-X),derivative_sub,
    derivative_sub,derivative_X_pow,derivative_X,ZMod.natCast_self] at v
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_one,eval_X,a,b,sub_self,mul_zero,
    zero_mul,zero_add,ZMod.pow_card,add_zero] at v
  have q:=power Q m x
  have r:=power R m x
  rw [a] at q
  rw [b] at r
  simp only [cross,eval_mul,eval_sub,eval_C]
  linear_combination eval x Q * eval x R * v - eval x (mask S) * eval x R * q +
    eval x (mask S) * eval x Q * r

theorem degree_cross (S:Finset F) (m:ℕ) (q:Q.natDegree=2) (r:R.natDegree=2) :
    (cross S m Q R).natDegree≤S.card+3:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · apply natDegree_mul_le.trans
    rw [degree_mask,natDegree_C,add_zero]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have :=natDegree_derivative_le Q
    omega
  apply natDegree_mul_le.trans
  have :=natDegree_derivative_le R
  omega

#print axioms relate

end
end Torus.Mirror.Spin.Duo
