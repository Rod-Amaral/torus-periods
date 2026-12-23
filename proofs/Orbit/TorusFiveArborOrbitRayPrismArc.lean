import TorusFiveArborOrbitRayPrismLink
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}

variable {i j k:Root} {P Q:Vec q}


theorem Rep.avoid (H:Plane a b) (A:Rep a b i u f) (B:Rep a b j v g)
    (N:i≠j) (w:K):(v-u)*(w^2-f)≠(g-f)*(w-u):=by
  intro L
  have C:=collinear (Rep.distinct H A B N) L a b
  obtain ⟨r,R,E⟩:=A
  obtain ⟨s,S,J⟩:=B
  have V:=H.point w
  rw [curve,←C,E,J,scale_blend] at V
  obtain ⟨G,T⟩:=no_pair H.toGood N V
  have Y:=(mul_eq_zero.mp T).resolve_right S
  rw [Y,sub_zero,one_mul] at G
  exact R G

theorem Rep.cap (H:Plane a b) (A:Rep a b i u f) (B:Rep a b j v g) (C:Rep a b k w h)
    (N:i≠j) (M:i≠k) (O:j≠k):(v-u)*(h-f)≠(g-f)*(w-u):=by
  intro L
  have V:=Rep.distinct H A B N
  have D:=Rep.distinct H A C M
  have U:=Rep.distinct H B C O
  have W:=collinear V L a b
  obtain ⟨r,R,E⟩:=A
  obtain ⟨s,S,J⟩:=B
  obtain ⟨t,T,Y⟩:=C
  rw [E,J,Y,scale_blend] at W
  refine triple N M O (mul_ne_zero ?_ R)
    (mul_ne_zero (div_ne_zero (sub_ne_zero.mpr D.symm) (sub_ne_zero.mpr V.symm)) S) T W
  intro Z
  have I:=(div_eq_one_iff_eq (sub_ne_zero.mpr V.symm)).mp (sub_eq_zero.mp Z).symm
  exact U.symm (sub_left_inj.mp I)

end
end Torus.Duplex.Reflection
