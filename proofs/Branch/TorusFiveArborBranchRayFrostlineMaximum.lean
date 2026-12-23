import TorusFiveArborBranchRayFrostlineBridge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}

theorem maximum (H:Lip 3 z) (W:Sees z f A) (P:PartialPrefix 3 3 3 z f A)
    (Q:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A) (K:5≤matrix f 2 i A)
    (U:11≤groupSize 3 3 f A) (X:x<3^2) (C:f (put i x)=A)
    (V:12≤need 2 3 4 (child z i) x) (Y:need 3 4 3 z (put i x)≤45):
    Flow.toll 3 3 z (put i x) 3 1+Flow.toll 3 3 z (put i x) 3 2≤7:=by
  let B:=tint 3 3 z (put i x)
  let M:=Orchard.bins 2 f (tint 3 3 z) A
  have E:Fixed 2 3 z f A i B:=pin H P Q X C
  have R₀:=ray_total 2 f (tint 3 3 z) A i B
  have R₁ (r:F) (R:r≠0):matrix f 2 i A+Matrix.rays M i B r≤9:=by
    have :=screen_three (W r R) i B
    dsimp only at this
    rw [E.sum] at this
    exact this
  have N₁:=R₁ _ one_ne_zero
  have N₂:=R₁ 2 (by decide)
  have L (r:F):0<Matrix.rays M i B r → matrix f 2 i A≤Flow.toll 3 3 z (put i x) 3 r:=
    fun L=>mirror_pos H P E X C L
  have L₁:=L 1;have L₂:=L 2
  have O:=ray_tail H P X C (B:=B) rfl 3
  rw [flow_parts] at Y
  dsimp only [M,Nat.reduceAdd] at R₀ N₁ N₂ L₁ L₂ O Y
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
