import TorusFiveArborPorchFinite
import TorusFiveArborPorchQuota
namespace Torus.Pencil.Arbor.Depth.Porch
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
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
variable {b₁' b₂' t₁ t₂ : F}

theorem required (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (S:3≤matrix (f ∘ put i) 1 o A) {clean:Bool}
    (N:clean=true → NoSix f):Constraint (matrix f 2) i A clean:=by
  intro u v L V M Y T D H P
  obtain ⟨I,J,K,r,R,U,Q⟩:=Caravan.route i A L V
  have E:Solid 3 1 ((f ∘ put i) ∘ put o) A:=Groups.enough S
  have B:(Caravan.slice f A i o).card=3:=(slice_size _ _ _ _).trans (full_size E)
  apply obstruction G I J K R U Q (slice_sub _ _ _ _) B (fun _ X _ Y=>linked G W S X Y) _ Y T
  apply each M H
  intro w A₁
  rcases P with R₁|⟨R₁,R₂⟩
  · exact N R₁ _ _ _ H A₁
  have F₁:=(pay G W (by omega:5≤matrix f 2 (i+u) D) A₁ R₁).1
  omega

theorem rule (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f) (i A:F) (K:5≤matrix f 2 i A)
    (S:3≤matrix (f ∘ put i) 1 o A):
    (matrix f 2 i A=6 → Constraint (matrix f 2) i A false →
      (busy (matrix f 2) i A → sumcol (matrix f 2) A≤15) → RawSix (matrix f 2) i A) ∧
    (matrix f 2 i A=5 → Constraint (matrix f 2) i A true →
      (busy (matrix f 2) i A → sumcol (matrix f 2) A≤14 ∧
      (sumcol (matrix f 2) A≤11 ∨ fives (matrix f 2) i A)) → RawFive (matrix f 2) i A):=by
  have E:=rows_of_layer G W
  have V:=Porch.finite _ (E 0) _ (E 1) _ (E 2)
  rw [labels_field] at V
  exact V (fun _ _ H=>⟨Matrix.rays_bound G.good G.tint H one_ne_zero,
    Matrix.rays_bound G.good G.tint H (by decide)⟩) i A K (avoid_four G W S)

end Torus.Pencil.Arbor.Depth.Porch
