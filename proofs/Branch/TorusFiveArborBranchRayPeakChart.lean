import TorusFiveArborBranchRayPeakCharge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


abbrev High (M:F→F→ℕ):ℕ:=max (sumcol M 0) (max (sumcol M 1) (sumcol M 2))
abbrev Low (M:F→F→ℕ):ℕ:=min (sumcol M 0) (min (sumcol M 1) (sumcol M 2))
def chart:List ℕ:=[909,1008,1108,1203,1204,1205,1206,1207,1302,1304,1305,1306,1400,1401,1404,1405,1800,1803]

def field3 (a b c:ℕ) (i:F):F→ℕ:=
  if i=0 then digit a else if i=1 then digit b else digit c

abbrev Gate (M:F→F→ℕ) (i A r:F):Prop:=
  7≤Matrix.rays M i A r ∧ 0<Matrix.rays M i A (-r) ∧ M i A=5

instance (M:F→F→ℕ) (i A r:F):Decidable (Strong M i A r):=by
  unfold Strong;infer_instance

abbrev Legal (M:F→F→ℕ):Prop:=
  (∀i u:F,0<M i u → Matrix.rays M i u 1≤9 ∧ Matrix.rays M i u 2≤9) ∧
  (∀i u:F,4≤M i u → (Strong M i u 1 ∨ Strong M i u 2) → sumcol M u+2*M i u≤24)

abbrev Pick (M:F→F→ℕ) (u:F):Prop:=
  ∃i r:F,r≠0 ∧ 4≤M i u ∧ sumcol M u≤3*M i u ∧ (Strong M i u r ∨ Gate M i u r)

abbrev Chart (M:F→F→ℕ):Prop:=
  100*High M+Low M∈chart ∧
  (High M<18 → ∀u:F,9≤sumcol M u → Pick M u) ∧
  (∀u:F,sumcol M u=18 → ∀i:F,M i u=6)

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

theorem finite_chart:∀a∈Matrix.labels,∀b∈Matrix.labels,∀c∈Matrix.labels,
    Legal (field3 a b c) → Chart (field3 a b c):=by decide +kernel

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
