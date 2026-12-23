import TorusFiveArborFrondUnder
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

theorem compare (G:Trial a D c (t+1) z f) (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (M:5*3^(a+t+2)≤6*groupSize 3 (a+t+2) (f ∘ put i) A)
    (N:5*3^(a+t+2)≤6*groupSize 3 (a+t+2) (f ∘ put l) B):
    A=B:=by
  have P:0<3^(a+t+2):=by positivity
  have T:=G.tint
  have J:=dry G W
  have U:=G.room A
  rw [show a+(t+1)+2=a+1+1+t+1 by omega] at T
  rw [show a+(t+1)+1=a+1+t+1 by omega] at J U
  rw [show a+t+2=a+1+1+t by omega] at M N P
  exact Fringe.unique (i:=i) (l:=l) (a:=a+1) (b:=t) J T G.small U
    (by omega) (by omega)

theorem solid_card (S:Solid 3 m f A):groupSize 3 m f A=3^m:=by
  unfold groupSize
  rw [filter_eq_self.mpr fun x X=>S x (mem_range.mp X),card_range]

theorem heavy (S:Solid 3 m f A):5*3^m≤6*groupSize 3 m f A:=by
  rw [solid_card S]
  omega

end Torus.Pencil.Arbor.Depth.Frond
