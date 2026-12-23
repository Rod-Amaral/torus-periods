import TorusFiveArborOrbitRayPrismMap
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}

variable {i j k:Root} {P Q:Vec q}


theorem scale_blend (P Q:Vec q) (r s t u:K):
    blend r s (scale t P) (scale u Q)=blend (r*t) (s*u) P Q:=by
  simp [scale,blend,mul_assoc]

theorem iso_blend (a b x y z u v w r s:K):
    blend r s (iso a b x y z) (iso a b u v w)=
      iso a b (r*x+s*u) (r*y+s*v) (r*z+s*w):=by
  simp only [blend,iso,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem Rep.not_on (H:Plane a b) (A:Rep a b i u f):f≠u^2:=by
  rintro rfl
  obtain ⟨r,R,E⟩:=A
  have B:=H.point u
  rw [curve,E,scale_mass,pair_mass] at B
  exact mul_ne_zero (pow_ne_zero _ R) H.two_ne B

theorem Rep.distinct (H:Plane a b) (A:Rep a b i u f) (B:Rep a b j v g)
    (N:i≠j):u≠v:=by
  rintro rfl
  obtain ⟨r,R,E⟩:=A
  obtain ⟨s,S,J⟩:=B
  have U:mass (blend 1 (-1) (scale r (center q i)) (scale s (center q j)))=0:=by
    rw [←E,←J,iso_blend,H.mass]
    ring
  rw [scale_blend,one_mul] at U
  exact R (no_pair H.toGood N U).1

theorem collinear (V:u≠v) (E:(v-u)*(h-f)=(g-f)*(w-u)) (a b:K):
    blend (1-(w-u)/(v-u)) ((w-u)/(v-u)) (iso a b 1 u f) (iso a b 1 v g)=
      iso a b 1 w h:=by
  have R:=sub_ne_zero.mpr V.symm
  rw [iso_blend]
  congr 1
  · ring
  · field_simp;ring
  field_simp
  linear_combination -E

end
end Torus.Duplex.Reflection
