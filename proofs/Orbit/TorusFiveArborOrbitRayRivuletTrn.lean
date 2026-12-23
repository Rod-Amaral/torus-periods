import TorusFiveArborOrbitRayRivuletFix
namespace Torus.Duplex.Ridge.Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:F} {p r s:Pt q}


def trn (x:F):G q:=affine 1 x one_ne_zero

@[simp] theorem trn_inf (x:F):act (trn x) none=none:=rfl
@[simp] theorem trn_eval (x y:F):act (trn x) (some y)=some (y+x):=by simp [trn]
@[simp] theorem trn_zero:trn (0:F)=1:=by
  apply ext
  rintro (_|x) <;> simp

theorem trn_mul (x y:F):trn x*trn y=trn (x+y):=by
  apply ext
  rintro (_|v) <;> simp [act_mul];ring

theorem trn_inv (x:F):(trn x)⁻¹=trn (-x):=by
  apply mul_left_cancel (a:=trn x)
  rw [mul_inv_cancel,trn_mul,add_neg_cancel,trn_zero]

theorem trn_inj :Function.Injective (trn (q:=q)):=by
  intro x y E
  have K:=congrArg (fun g=>act g (some 0)) E
  simpa using K

theorem fixes.trn (H:fixes g) (L:slope g=1):g=Rivulet.trn (bias g):=by
  apply ext
  rintro (_|x)
  · exact H
  rw [H.eval,L,one_mul,trn_eval]

theorem trn_conj (H:fixes g) (x:F):g*trn x*g⁻¹=trn (x*slope g):=by
  apply mul_right_cancel (b:=g)
  rw [inv_mul_cancel_right]
  apply ext
  rintro (_|y)
  · rw [act_mul,act_mul,trn_inf,H,trn_inf]
  rw [act_mul,act_mul,trn_eval,H.eval,H.eval,trn_eval]
  congr 1
  ring

theorem id_three (A:act g none=none) (B:act g (some 0)=some 0)
    (C:act g (some 1)=some 1):g=1:=by
  obtain ⟨a,b,L,rfl⟩:=fixes.form A
  simp at B C
  subst b
  simp at C
  subst a
  exact trn_zero

end
end Torus.Duplex.Ridge.Rivulet
