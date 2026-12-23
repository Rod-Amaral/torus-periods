import TorusFiveArborLandingGlobal
namespace Torus.Pencil.Arbor.Depth.Landing
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Jetty
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal

theorem per81 (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f) (i:F):Orchard.Mixed 2 (f ∘ put i):=by
  intro l A S
  have K:=twentyone (single_view G W i A) S
  have V:=all18 G W i A
  unfold matrix at V
  omega

theorem nine729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (i l h:F):
    Orchard.Mixed 2 (((f ∘ put i) ∘ put l) ∘ put h):=
  per81 (site81 H T i l) (fun _ _ S=>Atrium.no27 H T S) h

theorem no9 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 2 ((((f ∘ put i) ∘ put l) ∘ put h) ∘ put o) A):False:=
  nine729 H T i l h o A S

end Torus.Pencil.Arbor.Depth.Landing
