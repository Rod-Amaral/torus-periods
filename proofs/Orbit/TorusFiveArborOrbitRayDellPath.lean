import TorusFiveArborOrbitRayDellTurn
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

open Ridge.Rivulet
variable [Fact q.Prime] {X:Fin h → Dusk.Spot q} {i j:Fin h} {u v w:Word h}
local notation "F" => ZMod q
variable {A B:Mat (ZMod q)} {p r s:Pt q} {x y z a b:ZMod q}

theorem tracks (O:∀i,Dusk.outside (X i)) (w:Word h) (p:Pt q):
    ∃z:F,z≠0 ∧ sends (prod X w) p (path (route X O) w p) z ∧
      (rise X O).total w p*(prod X w).det=z^2:=by
  induction w with
  | nil=>exact ⟨1,one_ne_zero,sends.id p,by simp [Lift.total,prod,Mat.one,Mat.det]⟩
  | cons i w ih=>
    obtain ⟨z,N,B,E⟩:=ih
    let x:=path (route X O) w p
    have H:=scale_ne (O i) x
    refine ⟨scale (X i) x*z,mul_ne_zero H N,B.mul (shift (O i) _),?_⟩
    rw [Lift.total,prod,Mat.det_mul,mul_mul_mul_comm,E,mul_pow]
    change scale (X i) x^2/(base (X i)).det*(base (X i)).det*z^2=_
    rw [div_mul_cancel₀ _ (det_ne (O _))]

def radius (n:ℕ):ℕ:=((n+n)+(n+n))+((n+n)+(n+n))

theorem Safe.abelian (D:(2:F)≠0) (O:∀i,Dusk.outside (X i)) (V:Safe X (radius n)):
    Abelian (route X O) (n+n):=by
  apply (rise X O).abelian
  intro p w W
  obtain ⟨N,S,L,A⟩:=W
  rw [Lift.action,mul_one,Prod.mk.injEq] at A
  obtain ⟨z,Z,Y,K⟩:=tracks O w p
  rw [A.1] at Y
  rw [A.2,one_mul] at K
  exact V.closed D (fun i=>det_ne (O i)) L N S (Y.disc K.symm Z)

theorem Safe.clean (D:(2:F)≠0) (O:∀i,Dusk.outside (X i)) (V:Safe X (radius n)):
    Clean (route X O) n:=(V.abelian D O).clean

theorem Away.clear (O:∀i,Dusk.outside (X i)) (V:Away X m):
    ∀w:Word h,¬loop (route X O) m none w:=by
  intro w L
  obtain ⟨z,_,Y,_⟩:=tracks O w none
  rw [L.2.2.2] at Y
  exact V w L.2.2.1 L.2.1 L.1 Y.no_inf

end
end Torus.Duplex.Dell
