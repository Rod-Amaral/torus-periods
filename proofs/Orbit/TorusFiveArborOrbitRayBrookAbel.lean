import TorusFiveArborOrbitRayBrookZero
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


theorem Strong.sloped (L:Strong B K) (A:f∈B^2) (M:f≠1) (H:fixes f):
    Rivulet.slope f≠1:=by
  intro E
  have B:=L.lift (n:=16) A (by decide)
  rw [H.trn E] at B
  exact M ((H.trn E).trans ((congrArg trn (L.translation_zero B)).trans trn_zero))

theorem Strong.abelian (L:Strong B K) (A:f∈B^2) (B:g∈B^6)
    (H:fixes f) (J:fixes g):f*g=g*f:=by
  have Q:=L.comm A B
  have C:=((H.mul J).mul H.inv).mul J.inv
  have E:Rivulet.slope (f*g*f⁻¹*g⁻¹)=1:=by
    rw [slope_mul ((H.mul J).mul H.inv) J.inv,slope_mul (H.mul J) H.inv,slope_mul H J,
      slope_inv H,slope_inv J]
    have :=H.ne
    have :=J.ne
    field_simp
  have R:=C.trn E
  have D:=L.translation_zero (show trn (bias (f*g*f⁻¹*g⁻¹))∈_ from by rwa [←R])
  rw [D,trn_zero] at R
  exact mul_right_cancel (b:=f⁻¹*g⁻¹) (by rwa [←mul_assoc,←mul_assoc,mul_inv_cancel_right,mul_inv_cancel])

theorem Strong.finite_fixed (L:Strong B K):
    ∃x:F,∀g∈B^6,fixes g→act g (some x)=some x:=by
  obtain ⟨f,J,N⟩:=exists_mem_ne (L.large none) 1
  obtain ⟨A,H⟩:=mem_filter.mp J
  have C:fixes f:=H
  let a:=Rivulet.slope f
  let b:=bias f
  have D:1-a≠0:=sub_ne_zero.mpr (Ne.symm (L.sloped A N C))
  let x:=b/(1-a)
  have V (y:F):act f (some y)=some y↔y=x:=by
    rw [C.eval,Option.some.injEq]
    change a*y+b=y↔y=b/(1-a)
    rw [eq_div_iff D]
    constructor <;> intro H <;> linear_combination -H
  refine ⟨x,?_⟩
  intro g G R
  have W:act f (act g (some x))=act g (some x):=by
    rw [←act_mul,L.abelian A G C R,act_mul,(V x).mpr rfl]
  rw [R.eval] at W ⊢
  exact congrArg some ((V _).mp W)

end
end Torus.Duplex.Ridge.Brook
