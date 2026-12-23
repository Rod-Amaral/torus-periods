import TorusFiveArborOrbitRayDellMove
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

open Ridge.Rivulet
variable [Fact q.Prime] {X:Fin h → Dusk.Spot q} {i j:Fin h} {u v w:Word h}
local notation "F" => ZMod q
variable {A B:Mat (ZMod q)} {p r s:Pt q} {x y z a b:ZMod q}

def scale (t:Dusk.Spot q):Pt q → F
  | none=>1
  | some x=>if x=t.1 then t.1^2-t.2 else x-t.1

theorem scale_ne {t:Dusk.Spot q} (O:Dusk.outside t) (p:Pt q):scale t p≠0:=by
  cases p with
  | none=>exact one_ne_zero
  | some x=>
    rw [scale]
    split
    · exact sub_ne_zero.mpr O
    exact sub_ne_zero.mpr (by assumption)

theorem shift {t:Dusk.Spot q} (O:Dusk.outside t) (p:Pt q):
    sends (base t) p (act (Dusk.turn t) p) (scale t p):=by
  cases p with
  | none=>
    rw [Dusk.turn,Ridge.Mist.ray_top O]
    simp [sends,base,top,bot,scale]
  | some x=>
    by_cases U:x=t.1
    · subst x
      rw [Dusk.turn,Ridge.Mist.ray_pole O]
      rw [scale,ite_eq_left (show t.1=t.1 from rfl)]
      simp only [sends,base,top,bot,mul_one,mul_zero]
      constructor <;> ring
    rw [Dusk.turn,Ridge.Mist.ray_value O U]
    simp only [sends,base,top,bot,scale,ite_eq_right U,mul_one,one_mul]
    constructor
    · field_simp [sub_ne_zero.mpr U]
      ring
    ring

theorem back {t:Dusk.Spot q} (O:Dusk.outside t) (p:Pt q):
    act (Dusk.turn t) (act (Dusk.turn t) p)=p ∧
    scale t (act (Dusk.turn t) p)*scale t p= -(base t).det:=
  ((shift O p).mul (shift O _)).twice O

def route (X:Fin h → Dusk.Spot q) (O:∀i,Dusk.outside (X i)):Route (Pt q) h where
  go i p:=act (Dusk.turn (X i)) p
  back i p:=(back (O i) p).1

theorem det_ne {t:Dusk.Spot q} (O:Dusk.outside t):(base t).det≠0:=by
  rw [base_det]
  exact sub_ne_zero.mpr (Ne.symm O)

def rise (X:Fin h → Dusk.Spot q) (O:∀i,Dusk.outside (X i)):Lift (route X O) F where
  scale i p:=scale (X i) p^2/(base (X i)).det
  undo:=by
    intro i p
    have H:=det_ne (O i)
    simp only [route]
    rw [div_mul_div_comm,←mul_pow,(back (O i) p).2,neg_sq,sq]
    exact div_self (mul_ne_zero H H)

end
end Torus.Duplex.Dell
