import TorusFiveArborBranchRayRoutePairs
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


def doubles:List ℕ:=[2,11,20,101,110,200]
def leanRows:List ℕ:=[24,42,204,240,402,420]
def types:List ℕ:=[24,33,42,114,141,204,240,303,330,402,411,420]
def sharp:List ℕ:=[15,51,105,150,501,510]

abbrev Limit (M:F→F→ℕ) (n:ℕ):Prop:=
  ∀i u:F,0<M i u → Matrix.rays M i u 1≤n ∧ Matrix.rays M i u 2≤n

abbrev Lines (M:F→F→ℕ):Prop:=
  ∀i:F,∃u:F,M i u=2

abbrev Reaches (M:F→F→ℕ) (r:F) (n:ℕ):Prop:=
  ∃i u:F,0<M i u ∧ n≤Matrix.rays M i u r

abbrev Trace (M:F→F→ℕ):Prop:=
  (Lines M → Reaches M 1 2 ∧ Reaches M 2 2) ∧
  (Limit M 2 →
    (∀u:F,3≤sumcol M u → ∃h:F,M h u=2) ∧
    (Lines M → Matrix.label (sumcol M)∈leanRows) ∧
    (Matrix.label (sumcol M)∈types ∨ ∃u:F,sumcol M u=5))

set_option synthInstance.maxSize 9000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem finite_trace:∀a∈doubles,∀b∈doubles,∀c∈doubles,
    let M:=field3 a b c
    Limit M 3 → (∀u:F,sumcol M u≠6) → (∃i u:F,M i u=2) → Trace M:=by decide +kernel

theorem digits (M:F→ℕ) (Q:M 0+M 1+M 2≤9) (j:F):digit (Matrix.label M) j=M j:=by
  have K:(100*M 0+10*M 1+M 2)/10=10*M 0+M 1:=by omega
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
    simp [Matrix.label,digit,K,show (2:F)≠0 by decide,show (2:F)≠1 by decide] <;>omega

theorem read_matrix (Q:∀i:F,M i 0+M i 1+M i 2≤9):
    field3 (Matrix.label (M 0)) (Matrix.label (M 1)) (Matrix.label (M 2))=M:=by
  funext i u
  rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>
    simp [field3,digits _ (Q 0),digits _ (Q 1),digits _ (Q 2),
      show (2:F)≠0 by decide,show (2:F)≠1 by decide]

end Torus.Pencil.Arbor.Depth.BranchRay.Route
