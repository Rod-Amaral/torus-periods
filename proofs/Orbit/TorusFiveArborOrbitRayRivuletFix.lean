import TorusFiveArborOrbitRayRivuletMake
namespace Torus.Duplex.Ridge.Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}


def fixes (g:G q):Prop:=act g none=none
def slope (g:G q):F:=(act g (some 1)).getD 0-(act g (some 0)).getD 0
def bias (g:G q):F:=(act g (some 0)).getD 0

@[simp] theorem aff_slope (A:a≠0) (b:F):slope (affine a b A)=a:=by simp [slope]
@[simp] theorem aff_bias (A:a≠0) (b:F):bias (affine a b A)=b:=by simp [bias]

theorem fixes.form (H:fixes g):∃a b:F,∃A:a≠0,g=affine a b A:=by
  obtain ⟨a,b,c,d,C⟩:=chart.exists' g
  have E:=C.affine H
  subst c
  have K:a*d≠0:=by simpa using C.1
  obtain ⟨A,D⟩:=mul_ne_zero_iff.mp K
  refine ⟨a/d,b/d,div_ne_zero A D,?_⟩
  apply ext
  rintro (_|x)
  · exact H
  cases L:act g (some x) with
  | none=>exact False.elim (D (by simpa using C.pole L))
  | some y=>
    rw [aff_eval]
    apply congrArg some
    have V:=C.finite L
    field_simp
    linear_combination -V

theorem fixes.ne (H:fixes g):slope g≠0:=by
  obtain ⟨a,b,A,rfl⟩:=H.form
  rwa [aff_slope]

theorem fixes.eval (H:fixes g) (x:F):
    act g (some x)=some (slope g*x+bias g):=by
  obtain ⟨a,b,A,rfl⟩:=H.form
  rw [aff_slope,aff_bias,aff_eval]

theorem fixes.mul (H:fixes g) (L:fixes f):fixes (g*f):=by
  unfold fixes
  rw [act_mul,L,H]

theorem fixes.inv (H:fixes g):fixes g⁻¹:=by
  apply inj g
  rw [cancel',H]

theorem slope_mul (H:fixes g) (L:fixes f):slope (g*f)=slope g*slope f:=by
  have B (x:F):act (g*f) (some x)=some (slope g*(slope f*x+bias f)+bias g):=by
    rw [act_mul,L.eval,H.eval]
  unfold slope
  rw [B,B]
  change (slope g*(slope f*1+bias f)+bias g)-(slope g*(slope f*0+bias f)+bias g)=
    slope g*slope f
  ring

@[simp] theorem slope_one:slope (1:G q)=1:=by simp [slope]
theorem slope_inv (H:fixes g):slope g⁻¹=(slope g)⁻¹:=by
  have C:=slope_mul H H.inv
  rw [mul_inv_cancel,slope_one] at C
  exact mul_left_cancel₀ H.ne (C.symm.trans (mul_inv_cancel₀ H.ne).symm)

end
end Torus.Duplex.Ridge.Rivulet
