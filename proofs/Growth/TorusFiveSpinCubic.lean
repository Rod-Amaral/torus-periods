import TorusFiveSpinFiber
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Polynomial

def residual (D:Curve p) (y r s:F) : Polynomial F :=
  let J := C (D.a^2)*(X-C y)^2-C (D.a*(2*(1-D.a)*y-D.b))*(X-C y)+C ((1-D.a)*delta D y)
  let H := X^2-(C D.a*X^2+C D.b*X+C D.c)
  (X-C s+C r*J)*(X-C y)+J-H

theorem low_degree (D:Curve p) (y r s:F) : (residual D y r s).natDegree≤3 := by
  let J:Polynomial F := C (D.a^2)*(X-C y)^2-C (D.a*(2*(1-D.a)*y-D.b))*(X-C y)+C ((1-D.a)*delta D y)
  let H:Polynomial F := X^2-(C D.a*X^2+C D.b*X+C D.c)
  have j:J.natDegree≤2:=by
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply (natDegree_C_mul_le _ _).trans
        rw [natDegree_pow,natDegree_X_sub_C]
      · apply (natDegree_C_mul_le _ _).trans
        rw [natDegree_X_sub_C];decide
    rw [natDegree_C];decide
  have h:H.natDegree≤2:=by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [natDegree_X_pow]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X];decide)
    rw [natDegree_C];decide
  change ((X-C s+C r*J)*(X-C y)+J-H).natDegree≤3
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_add_le_of_degree_le ?_ (by omega)) (by omega)
  apply natDegree_mul_le.trans
  rw [natDegree_X_sub_C]
  exact Nat.add_le_add_right (natDegree_add_le_of_degree_le
    (by rw [natDegree_X_sub_C];decide) ((natDegree_C_mul_le _ _).trans j)) 1

theorem value (D:Curve p) (y r s t:F) :
    eval t (residual D y r s)=(t-s+r*jac D y t)*(t-y)+jac D y t-delta D t := by
  simp only [residual,eval_sub,eval_mul,eval_add,eval_C,eval_X,eval_pow]
  rfl

theorem no_flat {D:Curve p} (nz:delta D y≠0) (big:4≤V.card) (ny:∀t∈V,t≠y)
    (r s:F) (h:∀t∈V,offset D y t=r*slope D y t+s) : False := by
  have zero:residual D y r s=0:=by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f:=fun i:V=>i.val) Subtype.val_injective
    · intro i
      rw [value]
      have g:=h i.val i.property
      unfold offset slope at g
      have := sub_ne_zero.mpr (ny i.val i.property)
      field_simp at g
      linear_combination g
    rw [Fintype.card_coe]
    exact (low_degree _ _ _ _).trans_lt big
  have u:=value D y r s y
  rw [zero,eval_zero] at u
  unfold jac at u
  apply mul_ne_zero D.bend nz
  linear_combination u

#print axioms no_flat
end
end Torus.Mirror.Spin
