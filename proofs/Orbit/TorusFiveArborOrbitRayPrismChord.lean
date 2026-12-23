import TorusFiveArborOrbitRayPrismColor
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}

variable {i j k:Root} {P Q:Vec q}


theorem Rep.chord (H:Plane a b) (A:Rep a b i u f) (V:v≠w)
    (F:(w-v)*(f-v^2)=(w^2-v^2)*(u-v)):paint a b v≠paint a b w:=by
  have E:v≠u:=by
    intro I
    subst v
    exact mul_ne_zero (sub_ne_zero.mpr V.symm) (sub_ne_zero.mpr (Rep.not_on H A))
      (F.trans (by ring))
  have Z:=collinear E (show (u-v)*(w^2-v^2)=(f-v^2)*(w-v) by
    linear_combination -F) a b
  obtain ⟨r,R,Y⟩:=A
  let s:=(w-v)/(u-v)
  have S:s≠0:=div_ne_zero (sub_ne_zero.mpr V.symm) (sub_ne_zero.mpr E.symm)
  have J:curve a b w=blend (1-s) (s*r) (curve a b v) (center q i):=by
    rw [Y] at Z
    unfold curve s
    rw [←Z]
    simp [blend,scale,mul_assoc]
  have C:=flip H.toGood (H.point v) (mul_ne_zero S R) J (H.point w) (H.no_zero w)
  have L:2<q:=by have :=H.big;omega
  have N:=Loom.sign_ne L
  unfold paint
  rcases Loom.symbol L H.nonzero with W|W <;>rcases Loom.symbol L (H.no_zero v) with T|T <;>
    simp [C,W,T,N,N.symm]

end
end Torus.Duplex.Reflection
