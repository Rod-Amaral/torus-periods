import Mathlib.Tactic.ComputeDegree
import TorusFiveArborMixRoot
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

open Polynomial
variable {K:Param p}

def poly (K:Param p) (α β:F) (P Q:Polynomial F):Polynomial F:=
  test (C K.r) (C K.s) (C K.d) (C K.e) (C K.h) (C α) (C β) P Q

theorem value (K:Param p) (α β x:F) (P Q:Polynomial F):
    (poly K α β P Q).eval x=check K α β (P.eval x) (Q.eval x):=by
  simp only [poly,check,test,eval_sub,eval_mul,eval_pow,eval_C,eval_add]

theorem degrees (K:Param p) (α β:F):
    (poly K α β X 1).natDegree≤6 ∧ (poly K α β 1 X).natDegree≤6:=by
  constructor <;> simp only [poly,test,mul_one,one_mul,one_pow] <;> compute_degree

theorem bound (A:α≠0) (B:α≠1) (Z:∀x∈V,x≠0)
    (H:∀x∈V,∃w,w≠0 ∧ K.R w=α*K.R x ∧ K.Z w=α*K.Z x+β):V.card≤6:=by
  by_contra! R
  rcases K.alt with T|T
  · have E:poly K α β X 1=0:=by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f:=fun i:V=>i.val) Subtype.val_injective
      · intro i
        obtain ⟨w,W,D,G⟩:=H i i.property
        rw [value,eval_X,eval_one]
        exact root (Z _ i.property) (mul_one _).symm W D G
      rw [Fintype.card_coe]
      exact (degrees _ _ _).1.trans_lt R
    have Q:=value K α β 0 X 1
    rw [E,eval_zero,eval_X,eval_one] at Q
    exact left A B T β Q.symm
  have E:poly K α β 1 X=0:=by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f:=fun i:V=>i.val⁻¹) (inv_injective.comp Subtype.val_injective)
    · intro i
      obtain ⟨w,W,D,G⟩:=H i i.property
      rw [value,eval_X,eval_one]
      exact root (Z _ i.property) (mul_inv_cancel₀ (Z _ i.property)).symm W D G
    rw [Fintype.card_coe]
    exact (degrees _ _ _).2.trans_lt R
  have Q:=value K α β 0 1 X
  rw [E,eval_zero,eval_X,eval_one] at Q
  exact right A B T β Q.symm

#print axioms bound

end
end Torus.Mirror.Spin.Mixing
