import TorusFiveArborOrbitRayPrismMirror
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}

variable {i j k:Root} {P Q:Vec q}


def paint (a b u:K):Loom.B:=
  if (mark (curve a b u))^(q/2)=(mark (infinity a b))^(q/2) then 0 else 1

theorem flip (G:Good q) (E:mass P=0) (S:s≠0)
    (J:Q=blend r s P (center q i)) (H:mass Q=0) (N:mark Q≠0):
    (mark Q)^(q/2)= -((mark P)^(q/2)):=by
  have B:=congrArg mark (mirror_shape G E S J H)
  rw [scale_mark,mirror_mark] at B
  have R:r≠0:=fun Y=>N (by rw [B,Y];ring)
  have L:2<q:=by have :=G.big;omega
  have U:=sq_eq_one_iff.mpr (Loom.symbol L (pow_ne_zero 3 R))
  rw [B,mul_pow,pow_right_comm,U,one_mul,neg_eq_neg_one_mul,mul_pow,
    Loom.minus L G.one,neg_one_mul]

theorem Rep.one (H:Plane a b) (A:Rep a b i u f):paint a b u=1:=by
  obtain ⟨r,R,E⟩:=A
  have J:curve a b u=blend (u^2-f) r (infinity a b) (center q i):=by
    have V:=iso_blend a b 0 0 1 1 u f (u^2-f) 1
    rw [E] at V
    have W:blend (u^2-f) 1 (infinity a b) (scale r (center q i))=
        blend (u^2-f) r (infinity a b) (center q i):=by simp [blend,scale]
    rw [←W]
    simpa [infinity,curve] using V.symm
  have W:=flip H.toGood H.pole R J (H.point u) (H.no_zero u)
  have L:2<q:=by have :=H.big;omega
  have N:=Loom.sign_ne L
  unfold paint
  rcases Loom.symbol L H.nonzero with Z|Z <;>simp [W,Z,N,N.symm]

end
end Torus.Duplex.Reflection
