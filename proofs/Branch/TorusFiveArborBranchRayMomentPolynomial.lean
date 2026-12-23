import TorusFiveArborBranchRayMomentUniform
namespace Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}


open Polynomial
variable {S:Finset (ZMod p)} {g₁:ℕ→ZMod p}

theorem moment (V:Finset ℕ) (f:ℕ→F) (W:∀u:F,(V.filter (fun y=>f y=u)).card=c)
    (j:ℕ):∑y∈V,f y^j=∑u:F,(c:F)*u^j:=by
  rw [←sum_fiberwise V f (fun y=>f y^j)]
  refine sum_congr rfl ?_
  intro u _
  rw [sum_congr rfl (fun y Y=>congrArg (fun t:F=>t^j)
    (show f y=u from (mem_filter.mp Y).2)),sum_const,W,nsmul_eq_mul]

theorem vanish (W:∀t∈S,∀u:F,(V.filter (fun y=>f y-t*g₁ y=u)).card=c)
    (K:0<j) (J:j<S.card):∑y∈V,g₁ y^j=0:=by
  let L (y:ℕ):Polynomial F:=Polynomial.C (f y)+Polynomial.C (g₁ y)*Polynomial.X
  have B (y:ℕ):(L y).natDegree≤1:=by
    unfold L
    rw [natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have D (y:ℕ):(L y ^ j).coeff j=g₁ y^j:=by
    have :=Polynomial.coeff_pow_of_natDegree_le (m:=j) (B y)
    rw [mul_one] at this
    rw [this]
    simp [L]
  let T:=∑y∈V,L y^j
  let Q:=∑u:F,(c:F)*u^j
  have A:T=Polynomial.C Q:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (ι:=S)
      (f:=fun t=>-(t.val)) _ _ (by intro a b E;exact Subtype.ext (neg_injective E))
    · intro t
      simp only [T,Polynomial.eval_finsetSum,L,Polynomial.eval_pow,Polynomial.eval_add,
        Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,mul_neg,←sub_eq_add_neg]
      simpa only [mul_comm (g₁ _) _] using moment V _ (W _ t.property) j
    rw [natDegree_C,max_eq_left (Nat.zero_le _),Fintype.card_coe]
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ _) J
    intro y _
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left j (B y)
  have :=congrArg (fun t:Polynomial F=>t.coeff j) A
  simpa only [T,Polynomial.finsetSum_coeff,D,Polynomial.coeff_C,ite_eq_right K.ne'] using this

end Torus.Pencil.Arbor.Depth.BranchRay.Moment
