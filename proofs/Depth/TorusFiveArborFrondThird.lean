import TorusFiveArborFrondEnd
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

open Torus.Pencil.Arbor.Depth.Fringe
local notation "Trial" => Torus.Pencil.Arbor.Depth.Fringe.Stage

theorem third (S:Large a K c)
    (E:Barren 3 (d+1) t (a+t+1) (2*(a+1)+c+(d+1)+1+t) z)
    (L:Locked 3 (a+t+1) t (d+1) z f A) (T:Tint 3 (a+t+2) t z f)
    (P:PartialPrefix 3 (a+t+2) d z f A) (Q:Gentle (a+t+1) d z f A):
    groupSize 3 (a+t+2) f A≤3^(a+t+1):=by
  induction t generalizing z f with
  | zero=>exact finish S E L T P Q
  | succ t ih=>
    by_contra! R
    change 3^(a+t+2)<groupSize 3 (a+t+2+1) f A at R
    obtain ⟨i,X⟩:=Density.peak f A (a+t+2)
    have V:3^(a+t+2)<3*groupSize 3 (a+t+2) (f ∘ put i) A:=R.trans_le X
    have R₀:0<3^(a+t+2):=by positivity
    have Z:=shown (by omega:0<groupSize 3 (a+t+2) (f ∘ put i) A)
    have U:=L.step E T Z
    have W:=T.down E.good.lip i
    have M:=two_thirds (a:=a) (t:=t) (E.down i) U W
    have J:=align (a:=a+t+2) E.good.lip P Q R V (by rw [pow_succ'];omega)
    have Y:=ih (E.down i) U W J (Q.down E.good.lip i)
    rw [pow_succ'] at V
    omega

end Torus.Pencil.Arbor.Depth.Frond
