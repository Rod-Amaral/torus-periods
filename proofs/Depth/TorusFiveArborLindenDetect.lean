import TorusFiveArborLindenClose
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}
open Torus.Pencil.Arbor.Depth.Cypress

theorem Wing.detect (G:Wing z f) (D₀:Orchard.Mixed 4 f) (N:A≠B)
    (J:54≤Matrix.matrix f 4 i A)
    (V:0<Matrix.matrix f 4 (i+1) A) (W:0<Matrix.matrix f 4 (i-1) A)
    (X:0<Matrix.matrix f 4 (i+1) B) (Y:0<Matrix.matrix f 4 (i-1) B)
    (R:r≠0) (Z:∀x<3^5,f x=A→load 5 3 r z x=0):False:=by
  have P:OpenLevels 3 4 2 4 z f A:=by
    intro d T K
    obtain rfl:d=3:=by omega
    refine ⟨r,R,?_⟩
    intro x U C
    rw [Z _ U C]
    decide
  have H (j:F):0<Matrix.matrix f 4 j A:=by
    rcases (show ∀i j:F,j=i ∨ j=i+1 ∨ j=i-1 by decide) i j with rfl|rfl|rfl
    · omega
    · exact V
    exact W
  have L:Low (child z i) (f ∘ put i) A 3:=by
    intro x U C s S
    by_contra! K
    exact G.star D₀ P J V W (combined G R Z H U C S K)
  obtain ⟨u,v,E,F₁,F₂⟩:=G.pair i J
  exact meet (G.good.restrict i) (G.tint.down G.good.lip i) (G.quiet D₀ P i u F₁)
    (G.quiet D₀ P i v F₂) (Or.inr (G.center N X Y)) L E F₁ F₂

end Torus.Pencil.Arbor.Depth.Linden
