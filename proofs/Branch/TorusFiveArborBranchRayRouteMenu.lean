import TorusFiveArborBranchRaySummitGeneral
import TorusFiveArborChordWhole
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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


abbrev Full (M:F→F→ℕ):Prop:=
  6≤Low M ∧ High M≤12

abbrev Good (M:F→F→ℕ):Prop:=
  (∀u:F,Pick M u) ∧ (∀i u:F,1<M i u → 4≤M i u ∧
    0<Matrix.rays M i u 1 ∧ 0<Matrix.rays M i u 2)

abbrev Tip (M:F→F→ℕ) (u:F):Prop:=
  (∀i:F,M i u=6) ∧
  ((∀i:F,M i (u+1)=0 ∨ M i (u-1)=0) ∨
    (∀i:F,M i (u+1)=M 0 (u+1) ∧ M i (u-1)=M 0 (u-1) ∧
      0<M i (u+1) ∧ 0<M i (u-1)))

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

theorem finite_menu:∀a∈Matrix.labels,∀b∈Matrix.labels,∀c∈Matrix.labels,
    let M:=field3 a b c
    Legal M → (Full M → Good M) ∧ ∀u:F,sumcol M u=18 → Tip M u:=by decide +kernel

theorem menu (G:Basin z g):
    let M:=matrix g 2
    (Full M → Good M) ∧ ∀u:F,sumcol M u=18 → Tip M u:=by
  have K:=mixed G
  have P:=finite_menu _ (G.table K 0).1 _ (G.table K 1).1 _ (G.table K 2).1
  rw [decode] at P
  apply P
  refine ⟨fun _ _ I=>⟨Matrix.rays_bound G.good G.color I one_ne_zero,
    Matrix.rays_bound G.good G.color I (by decide)⟩,?_⟩
  intro i u D E
  rcases E with E|E
  · exact G.upper K D one_ne_zero E
  exact G.upper K D (by decide:(2:F)≠0) E

end Torus.Pencil.Arbor.Depth.BranchRay.Route
