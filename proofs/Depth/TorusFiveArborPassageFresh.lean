import TorusFiveArborPassageCharge
namespace Torus.Pencil.Arbor.Depth.Passage
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f g : ℕ → ZMod p}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Jetty
local notation "F" => ZMod 3
variable {M:ℕ}

variable {f g:ℕ→F} {i l A B:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix

theorem fee (H:Feasible 3 6 14 z) (P:Prefix 3 6 4 z)
    (Q:Prefix 3 5 4 (child z i)) (l:F):
    Flow.Budget 3 3 3 4 5 (child (child z i) l):=by
  have W:Flow.Budget 3 5 3 4 9 z:=Flow.root_budget H (b:=3) (D:=4) rfl
  have V:Flow.Budget 3 4 3 4 7 (child z i):=descend (M:=7) W H.lip P i
  exact descend (M:=5) V (H.restrict i).lip Q l

theorem fresh (H:Feasible 3 6 14 z) (P:Prefix 3 6 4 z)
    (Q:Tint 3 5 4 (child z i) g):Orchard.Mixed 4 g:=by
  intro l A S
  obtain ⟨c,C⟩:=(Cleft.inside (H.restrict i).lip Q S).tint
  exact Confluence.impossible (z:=child (child z i) l) (g:=c)
    ⟨(H.restrict i).restrict l,C,fee H P (prefix_tint Q) l⟩

end Torus.Pencil.Arbor.Depth.Passage
