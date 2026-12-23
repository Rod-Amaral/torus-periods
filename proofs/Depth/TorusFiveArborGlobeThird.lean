import TorusFiveArborBranchRayTipRound
import TorusFiveArborGlobeComplete
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}

open Torus.Pencil.Arbor.Depth.BranchRay.Tips
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Duet Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves

theorem frozen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 t z f)
    (V:Binary 6 f v w) (N:v≠w) (L:2≤t) (U:t≤5):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^t∣(y:ℤ)-x→(3:ℤ)^(t+1)∣z y-z x:=
  frozen729_if (front (by decide)) no_seven H T V N L U

end Torus.Pencil.Arbor.Depth.Globe
