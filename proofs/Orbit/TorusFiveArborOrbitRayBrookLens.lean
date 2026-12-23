import TorusFiveArborOrbitRayBrookBoost
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


theorem mirror_inv :(mirror q)⁻¹=mirror q:=by
  apply Rivulet.ext
  intro p
  apply inj (mirror q)
  rw [cancel',mir_eval,mir_eval,invert_twice]

def bend (x y z:F):G q:=trn x*mirror q*trn y*mirror q*trn z

theorem bend_inv (x y z:F):(bend x y z)⁻¹=bend (-z) (-y) (-x):=by
  simp [bend,mul_inv_rev,mirror_inv,trn_inv,mul_assoc]

theorem bend_top (N:y≠0) (x z:F):act (bend x y z) none=some (y⁻¹+x):=by
  simp [bend,act_mul,invert,N]

theorem bend_one (N:y≠0) (x z:F):act (bend x y z) (some (1-(y⁻¹+z)))=
    some (y⁻¹+x-(y⁻¹)^2):=by
  rw [bend,act_mul,act_mul,act_mul,act_mul,trn_eval,
    show 1-(y⁻¹+z)+z=1-y⁻¹ by ring,mir_eval]
  by_cases E:1-y⁻¹=0
  · have H:y⁻¹=1:=(sub_eq_zero.mp E).symm
    rw [H]
    simp [invert]
  have C:(1-y⁻¹)⁻¹+y≠0:=by
    intro K
    have H:=congrArg (fun t=>t*(1-y⁻¹)) K
    rw [add_mul,inv_mul_cancel₀ E,mul_sub,mul_one,mul_inv_cancel₀ N,zero_mul] at H
    exact N (by linear_combination H)
  simp only [invert,ite_eq_right E,trn_eval,mir_eval,ite_eq_right C]
  congr 1
  have H:((1-y⁻¹)⁻¹+y)⁻¹=y⁻¹-(y⁻¹)^2:=by
    apply mul_left_cancel₀ C
    rw [mul_inv_cancel₀ C]
    rw [show y⁻¹-(y⁻¹)^2=(1-y⁻¹)*y⁻¹ by ring,←mul_assoc,add_mul,inv_mul_cancel₀ E]
    field_simp
    ring
  rw [H]
  ring

theorem bend_eq {x' y' z':F} (N:y≠0) (M:y'≠0) (E:bend x y z=bend x' y' z'):
    y=y' ∨ y= -y':=by
  have A:=congrArg (fun f=>act f none) E
  have B:=congrArg (fun f=>act f⁻¹ none) E
  simp only [bend_top N,bend_top M,Option.some.injEq] at A
  simp only [bend_inv,bend_top (neg_ne_zero.mpr N),bend_top (neg_ne_zero.mpr M),
    inv_neg,Option.some.injEq] at B
  have H:=bend_one N x z
  rw [E,show y⁻¹+z=y'⁻¹+z' by linear_combination -B,bend_one M,Option.some.injEq] at H
  have W:(y⁻¹)^2=(y'⁻¹)^2:=by linear_combination H+A
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp W with H|H
  · exact Or.inl (inv_injective H)
  exact Or.inr (inv_injective (by rw [inv_neg];exact H))

end
end Torus.Duplex.Ridge.Brook
