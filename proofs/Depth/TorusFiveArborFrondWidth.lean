import TorusFiveArborFrondEight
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

theorem long (V:2324522933≤a+1)
    (H:Feasible 3 (a+t+2) (2*(a+t+2)+2) z) (T:Tint 3 (a+t+2) t z f)
    (N:¬Fringe.Rich (a+t+1) (t+1) z f):
    ∃A B:F,8*3^(a+t+2)≤9*groupSize 3 (a+t+2) f A ∧ Except (a+t+1) (t+1) t z f A B:=
  eight (long_suffix V) (Torus.Pencil.Fuse.Arbor.ternaryLower (by omega)) (by omega) H T N

theorem short (V:4≤a+1)
    (H:Feasible 3 (a+t+2) (2*(a+t+2)+2) z) (T:Tint 3 (a+t+2) t z f)
    (N:¬Fringe.Rich (a+t+1) (t+1) z f):
    ∃A B:F,5*3^(a+t+2)≤6*groupSize 3 (a+t+2) f A ∧ Except (a+t+1) (t+1) t z f A B:=by
  have G:Trial a (t+1) 2 t z f:=by
    refine ⟨?_,T,fun _ d L I=>by omega,by omega,by omega,Torus.Pencil.Fuse.Arbor.ternaryLower V⟩
    rwa [show 2*(a+1)+2+(t+1)+1+t=2*(a+t+2)+2 by omega]
  exact at_most_one G (Torus.Pencil.Fuse.Arbor.ternaryLower (by omega)) N

end Torus.Pencil.Arbor.Depth.Frond
