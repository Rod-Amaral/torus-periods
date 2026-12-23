import TorusFiveArborFrondRows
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

theorem half (G:Trial a D c (t+1) z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (I:l≠i) (V:B≠A) (S:Solid 3 (a+t+2) (f ∘ put i) A):
    2*groupSize 3 (a+t+2) (f ∘ put l) B≤3^(a+t+2):=by
  have P:0<3^(a+t+2):=by positivity
  have T:=G.tint
  have J:=dry G W
  have U:=G.room A
  rw [show a+(t+1)+2=a+1+1+t+1 by omega] at T
  rw [show a+(t+1)+1=a+1+t+1 by omega] at J U
  rw [show a+t+2=a+1+1+t by omega] at P S ⊢
  have M:=solid_card S
  have Q:Density.Settled 3 (a+1+1+t) (t+1) (f ∘ put i) A:=fun _ _ y Y _ _=>S _ Y
  have R:=div_ne_zero (sub_ne_zero.mpr V) (sub_ne_zero.mpr I)
  have L:=Density.member I (A:=A) (B:=B) (div_mul_cancel₀ _ (sub_ne_zero.mpr I)).symm f (a+1+1+t)
  rcases Fringe.meet (b:=t) (a:=a+1) J T G.small U Q R (by omega) with K|K <;>omega

end Torus.Pencil.Arbor.Depth.Frond
