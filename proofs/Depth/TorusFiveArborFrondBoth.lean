import TorusFiveArborFrondRare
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

theorem supported (G:Trial a (d+1) c (t+1) z f)
    (W:2*(a+2)+c≤heightIndex 3 (a+2))
    (N:Alone (a+t+2) (d+1) z f B)
    (M:Moves 3 (a+t+3) f) (P:PartialPrefix 3 (a+t+3) (d+1) z f B)
    (I:l≠i) (V:Present 3 (a+t+2) (f ∘ put l) B)
    (U:Present 3 (a+t+2) (f ∘ put i) B):
    Trial a (d+1) c t (child z i) (f ∘ put i) ∧
    Moves 3 (a+t+2) (f ∘ put i) ∧
    PartialPrefix 3 (a+t+2) (d+1) (child z i) (f ∘ put i) B:=by
  have H:=rare G W N M
  have J:=varying H V
  have R:=varying H U
  have D₀:=descend G I J
  obtain ⟨A,T⟩:=main D₀ W (B:=B) (fun C Y=>N C (Y.up G.good))
  refine ⟨D₀,R,preserve G.good P I V T ?_⟩
  rintro rfl
  obtain ⟨x,X,y,Y,L⟩:=R
  exact L ((T.frozen x X).trans (T.frozen y Y).symm)

end Torus.Pencil.Arbor.Depth.Frond
