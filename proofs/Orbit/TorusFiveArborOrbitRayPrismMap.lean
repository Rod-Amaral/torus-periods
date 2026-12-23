import TorusFiveArborOrbitRayPrismTriple
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}


def Rep (a b:K) (i:Root) (u v:K):Prop:=∃r:K,r≠0 ∧ iso a b 1 u v=scale r (center q i)

theorem Plane.inverse (H:Plane a b) (P:Vec q):∃x y z,iso a b x y z=scale 2 P:=by
  obtain ⟨X,Y,Z⟩:=P
  refine ⟨Z-a*X-b*Y,-b*X+a*Y,Z+a*X+b*Y,?_⟩
  simp only [iso,scale,Prod.mk.injEq]
  exact ⟨by linear_combination -2*X*H.sum,by linear_combination -2*Y*H.sum,by ring⟩

theorem scalar_iso (x y z r:K):iso a b (r*x) (r*y) (r*z)=scale r (iso a b x y z):=by
  simp only [iso,scale,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem scalar_scalar (r s:K) (P:Vec q):scale r (scale s P)=scale (r*s) P:=by
  simp [scale,mul_assoc]

theorem Plane.rep (H:Plane a b) (i:Root):∃u v:K,Rep a b i u v:=by
  obtain ⟨x,y,z,E⟩:=H.inverse (center q i)
  have V:=congrArg Reflection.mass E
  rw [H.mass,scale_mass,pair_mass] at V
  have X:x≠0:=by
    intro W
    rw [W,zero_mul] at V
    apply H.two
    have B:(4:K)≠0:=by simpa only [show (2:K)*2=4 by ring] using mul_ne_zero H.two_ne H.two_ne
    have G:y^2= -2:=by apply mul_left_cancel₀ B;linear_combination -V
    rw [←G];exact IsSquare.sq _
  refine ⟨x⁻¹*y,x⁻¹*z,x⁻¹*2,mul_ne_zero (inv_ne_zero X) H.two_ne,?_⟩
  have L:=scalar_iso (a:=a) (b:=b) x y z x⁻¹
  rwa [inv_mul_cancel₀ X,E,scalar_scalar] at L

end
end Torus.Duplex.Reflection
