import TorusFiveArborOrbitRayTideTransfer
namespace Torus.Duplex.Ridge.Mist
open Tide Peel
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}

variable {X Y:ZMod q→ZMod q} {U V:Finset (ZMod q)} {t l:ZMod q}


def ray (x t:F):G q:=
  if H:x^2≠t then trn x*affine (x^2-t) 0 (sub_ne_zero.mpr H)*mirror q*trn (-x)
  else 1

theorem ray_top (H:x^2≠t):act (ray x t) none=some x:=by
  simp [ray,H,act_mul,invert]

theorem ray_pole (H:x^2≠t):act (ray x t) (some x)=none:=by
  simp [ray,H,act_mul,invert]

theorem ray_value (H:x^2≠t) (M:y≠x):
    act (ray x t) (some y)=some ((x*y-t)/(y-x)):=by
  have E:y+ -x≠0:=by rw [←sub_eq_add_neg];exact sub_ne_zero.mpr M
  rw [ray,dite_eq_left H]
  simp only [act_mul,trn_eval,mir_eval,invert,ite_eq_right E,
    aff_eval,add_zero]
  congr 1
  rw [←sub_eq_add_neg]
  field_simp [sub_ne_zero.mpr M]
  ring

theorem ray_line (H:x^2≠t) (M:act (ray x t) (some y)=some z):
    t=(y+z)*x-y*z:=by
  by_cases L:y=x
  · subst y;rw [ray_pole H] at M;contradiction
  rw [ray_value H L,Option.some.injEq,div_eq_iff (sub_ne_zero.mpr L)] at M
  linear_combination -M

theorem ray_product (A:x^2≠t) (B:y^2≠l) (N:x≠y)
    (J:Rivulet.chart (ray x t/ray y l) a b c e):
    c≠0 ∧ c*l=(a-e)*y+b:=by
  let g:=ray x t/ray y l
  have H:g*ray y l=ray x t:=by unfold g;simp [div_eq_mul_inv]
  have C:act g (some y)=some x:=by
    rw [←ray_top B,←act_mul,H,ray_top A]
  have D:act g (some ((y*x-l)/(x-y)))=none:=by
    rw [←ray_value B N,←act_mul,H,ray_pole A]
  have E:=J.pole D
  have I:=J.finite C
  have L:x-y≠0:=sub_ne_zero.mpr N
  constructor
  · intro R
    have V:e=0:=by simpa [R] using E
    apply J.1
    rw [R,V]
    ring
  field_simp at E
  linear_combination -E-I

end
end Torus.Duplex.Ridge.Mist
