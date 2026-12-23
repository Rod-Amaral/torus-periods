import TorusFiveArborBranchRayRoutePush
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


abbrev Costs (M:F→F→ℕ) (n:ℕ):Prop:=
  ∃i u:F,3≤M i u ∧ n≤sumcol M u+2*M i u+3

set_option synthInstance.maxSize 9000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem finite_simple:∀a∈leanRows,∀b∈leanRows,∀c∈leanRows,
    let M:=field3 a b c
    Limit M 5 → Reaches M 1 4 ∧ Reaches M 2 4 ∧ Costs M 21:=by decide +kernel

theorem finite_costs:∀a∈types,∀b∈types,∀c∈types,
    let M:=field3 a b c
    Limit M 5 → Costs M 18:=by decide +kernel

theorem Crown.limit (G:Crown z g A):Limit (table 2 4 z g A) 5:=by
  have K (r:F) (R:r≠0) (i u:F) (P:0<table 2 4 z g A i u):
      Matrix.rays (table 2 4 z g A) i u r≤5:=by
    obtain ⟨x,X,C,V⟩:=price G.basin.good.lip G.basin.color r P
    have :=G.below r R x X C
    rw [G.size] at this
    norm_num only [Nat.reduceAdd] at V
    omega
  exact fun _ _ P=>⟨K 1 one_ne_zero _ _ P,K 2 (by decide) _ _ P⟩

theorem Crown.size_le (G:Crown z g A):
    let M:=table 2 4 z g A
    ∀i:F,M i 0+M i 1+M i 2≤9:=by
  intro M i
  unfold M;rw [table_size,G.form.1 i];decide

end Torus.Pencil.Arbor.Depth.BranchRay.Route
