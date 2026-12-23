import TorusFiveArborOrbitRayLoomField
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]


def stain (D u:ZMod q):B:=if (u^2-D)^(q/2)=1 then 0 else 1

theorem difference {u D:ZMod q} (H:¬IsSquare D):u^2-D≠0:=
  sub_ne_zero.mpr (fun E=>H (by rw [←E];exact IsSquare.sq _))

theorem colors_opposed (O:2<q) {u v w D:ZMod q} (H:¬IsSquare D)
    (G:¬IsSquare (u^2-D)) (C:v≠w) (L:(w-v)*(D-v^2)=(w^2-v^2)*(u-v)):
    stain D v≠stain D w:=by
  have Y:D=(v+w)*u-v*w:=by
    apply mul_right_cancel₀ (sub_ne_zero.mpr C.symm)
    linear_combination L
  have R:(v^2-D)*(w^2-D)=(u^2-D)*(v+w)^2:=by rw [Y];ring
  have M:v+w≠0:=by
    intro N
    exact mul_ne_zero (difference H) (difference H) (R.trans (by rw [N];ring))
  have A:=(symbol O (difference (u:=v) H))
  have B:=(symbol O (difference (u:=w) H))
  have E:=(symbol O M)
  have J:(v^2-D)^(q/2)*(w^2-D)^(q/2)=-1:=by
    rw [←mul_pow,R,mul_pow,minus O G,pow_right_comm,(sq_eq_one_iff.mpr E),mul_one]
  have Z:=sign_ne O
  unfold stain
  rcases A with A|A <;> rcases B with B|B <;>
    simp [A,B,Z,Z.symm] at J ⊢

theorem two_points (O:2<q):∃S:Scheme q,S.hot.card=2:=by
  obtain ⟨D,H,G⟩:=twins O
  have A (u:ZMod q) (U:u∈({1,-1}:Finset (ZMod q))):¬IsSquare (u^2-D):=by
    simp only [mem_insert,mem_singleton] at U
    rcases U with rfl|rfl <;> simpa using G
  refine ⟨⟨O,{1,-1},fun _=>D,stain D,?_,?_,?_,?_⟩,by simp [sign_ne O]⟩
  · intro u U
    simp [stain,minus O (A u U),(sign_ne O).symm]
  · intro u _ v _ N w E
    apply mul_ne_zero (sub_ne_zero.mpr N.symm) (difference (u:=w) H)
    rw [E,sub_self,zero_mul]
  · intro u U v V N w W X Y
    simp only [mem_insert,mem_singleton] at U V W
    grind
  intro u U v w N E
  exact colors_opposed O H (A u U) N E

end Torus.Duplex.Loom
