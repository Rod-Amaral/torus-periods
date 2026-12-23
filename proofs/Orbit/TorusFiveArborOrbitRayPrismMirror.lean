import TorusFiveArborOrbitRayPrismArc
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}

variable {i j k:Root} {P Q:Vec q}


def dot (P Q:Vec q):K:=P.1*Q.1+P.2.1*Q.2.1+P.2.2*Q.2.2

def reflect (P Q:Vec q):Vec q:=blend 1 (-(dot P Q)) P Q

theorem norm_rule (P Q:Vec q) (r s:K):mass (blend r s P Q)=
    r^2*mass P+2*r*s*dot P Q+s^2*mass Q:=by
  simp only [mass,blend,dot]
  ring

theorem mirror_shape (G:Good q) (E:mass P=0) (S:s≠0)
    (J:Q=blend r s P (center q i)) (H:mass Q=0):
    Q=scale r (reflect P (center q i)):=by
  rw [J,norm_rule,E,pair_mass] at H
  have U:s= -r*dot P (center q i):=by
    apply mul_left_cancel₀ (mul_ne_zero (twice_nonzero (by have :=G.big;omega:2<q)) S)
    linear_combination H
  rw [J,U]
  simp only [scale,reflect,blend,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem mirror_mark (P:Vec q) (i:Root):mark (reflect P (center q i))= -mark P:=by
  obtain ⟨X,Y,Z⟩:=P
  rcases i with ⟨i,u⟩
  cases i <;> cases u <;> simp [mark,reflect,blend,dot,center,sign] <;> ring

theorem scale_mark (P:Vec q) (t:K):mark (scale t P)=(t^3)^2*mark P:=by
  simp only [mark,scale];ring

end
end Torus.Duplex.Reflection
