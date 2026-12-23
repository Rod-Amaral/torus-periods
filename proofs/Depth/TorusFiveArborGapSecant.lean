import TorusFiveArborGapQuad
namespace Torus.ArcGap
open Finset
variable {K I:Type} [Field K] {X Y:I→K}
noncomputable section

def Surface (a b c w x:K):Prop:=w=a*x^2+b*x*w+c*w^2

variable {a b c r x s y t z:K}

theorem secant_cost (U:Surface a b c r x) (V:Surface a b c s y)
    (J:Surface a b c t z) (D:(s-r)*(z-x)=(y-x)*(t-r))
    (N:s≠r ∨ y≠x) (M:t≠r ∨ z≠x) (L:t≠s ∨ z≠y):
    a*(y-x)^2+b*(y-x)*(s-r)+c*(s-r)^2=0:=by
  obtain ⟨k,E,F⟩:∃k,t=r+k*(s-r) ∧ z=x+k*(y-x):=by
    rcases N with N|N
    · have h:=sub_ne_zero.mpr N
      refine ⟨(t-r)/(s-r),by field_simp;ring,?_⟩
      field_simp
      linear_combination D
    have h:=sub_ne_zero.mpr N
    refine ⟨(z-x)/(y-x),?_,by field_simp;ring⟩
    field_simp
    linear_combination -D
  subst t z
  have P:k≠0:=by intro e;simp [e] at M
  have Q:k≠1:=by intro e;simp [e] at L
  apply mul_left_cancel₀ (mul_ne_zero P (sub_ne_zero.mpr Q))
  unfold Surface at U V J
  linear_combination (1-k)*U+k*V-J

theorem Surface.radial (U:Surface a b c r x) (V:Surface a b c s y)
    (A:a≠0) (R:r≠0) (S:s≠0) (N:s≠r ∨ y≠x):
    a*(y-x)^2+b*(y-x)*(s-r)+c*(s-r)^2≠0:=by
  intro E
  unfold Surface at U V
  have B:r*y=s*x:=by
    apply sub_eq_zero.mp
    apply (sq_eq_zero_iff).mp
    apply mul_left_cancel₀ A
    linear_combination r*s*E+s*(r-s)*U+r*(s-r)*V
  have H:s=r:=by
    apply mul_left_cancel₀ (mul_ne_zero R S)
    linear_combination s^2*U-r^2*V-(a*(s*x+r*y)+b*r*s)*B
  subst s
  exact N.elim (fun h=>h rfl) (fun h=>h (mul_left_cancel₀ R B))

end
end Torus.ArcGap
