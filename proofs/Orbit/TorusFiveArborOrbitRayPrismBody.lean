import TorusFiveArborOrbitRayPrismField
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}


abbrev Vec (q:ℕ):=ZMod q × ZMod q × ZMod q

def blend (r s:K) (P Q:Vec q):Vec q:=
  (r*P.1+s*Q.1,r*P.2.1+s*Q.2.1,r*P.2.2+s*Q.2.2)

def mass (P:Vec q):K:=P.1^2+P.2.1^2+P.2.2^2

def mark (P:Vec q):K:=
  (P.1^2-P.2.1^2)*(P.2.1^2-P.2.2^2)*(P.2.2^2-P.1^2)

def iso (a b x y z:K):Vec q:=
  (a*(x-z)+2*b*y,b*(x-z)-2*a*y,x+z)

def curve (a b u:K):Vec q:=iso a b 1 u (u^2)
def infinity (a b:K):Vec q:=iso a b 0 0 1

structure Plane (a b:K):Prop extends Good q where
  sum:a^2+b^2= -1

theorem Plane.two_ne (H:Plane a b):(2:K)≠0:=twice_nonzero (by have :=H.big;omega)

theorem Plane.mass (H:Plane a b) (x y z:K):
    Reflection.mass (iso a b x y z)=4*(x*z-y^2):=by
  simp only [Reflection.mass,iso]
  linear_combination ((x-z)^2+4*y^2)*H.sum

theorem Plane.point (H:Plane a b) (u:K):Reflection.mass (curve a b u)=0:=by
  rw [curve,H.mass];ring

theorem Plane.pole (H:Plane a b):Reflection.mass (infinity a b)=0:=by
  rw [infinity,H.mass];ring

theorem independent (H:Plane a b) (X:x≠0 ∨ z≠0) (Y:iso a b x y z=(0,0,0)):False:=by
  simp only [iso,Prod.mk.injEq] at Y
  obtain ⟨A,B,C⟩:=Y
  have E:x=z:=by
    apply sub_eq_zero.mp
    linear_combination (x-z)*H.sum-a*A-b*B
  have J:x=0:=by
    apply (mul_eq_zero.mp (show (2:K)*x=0 by linear_combination C+E)).resolve_left H.two_ne
  exact X.elim (fun h=>h J) (fun h=>h (E.symm.trans J))

end
end Torus.Duplex.Reflection
