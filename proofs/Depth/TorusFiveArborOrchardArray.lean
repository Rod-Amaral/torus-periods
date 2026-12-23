import TorusFiveArborOrchardTrio
namespace Torus.Pencil.Arbor.Depth.Orchard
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

def catalog:List ℕ:=[108,207,306,405,504,603,702,801,10008,10107,10206,10305,10404,10503,10602,10701,10800,20007,20106,20205,20304,20403,20502,20601,20700,30006,30105,30204,30303,30402,30501,30600,40005,40104,40203,40302,40401,40500,50004,50103,50202,50301,50400,60003,60102,60201,60300,70002,70101,70200,80001,80100]
def starts:List ℕ:=[70002,70101,70200,80001,80100]

abbrev Cost (M:F→F→ℕ):Prop:=
  ∀i A:F,0<M i A →
    Matrix.rays M i A 1≤9 ∧ Matrix.rays M i A 2≤9 ∧
    (7≤M i A → 0<Matrix.rays M i A 1 → 0<Matrix.rays M i A 2 →
      2*M i A+sumcol M A≤27)

abbrev Remains (M:F→F→ℕ):Prop:=
  M 0 0=7 ∧ M 1 0=3 ∧ M 2 0=3 ∧ (∃u:F,M 1 u=6 ∧ M 2 u=6) ∧
  Matrix.rays M 0 0 1=6 ∧ Matrix.rays M 0 0 2=6

set_option synthInstance.maxSize 18000
set_option maxHeartbeats 60000000
set_option maxRecDepth 11000

theorem finite:∀a∈starts,∀b∈catalog,∀c∈catalog,
    Cost (Survey.sample a b c) → Remains (Survey.sample a b c):=by decide +kernel

theorem rows:∀a∈List.range 9,∀b∈List.range 9,∀c∈List.range 9,a+b+c=9 →
    10000*a+100*b+c∈catalog ∧ (7≤a → 10000*a+100*b+c∈starts):=by decide +kernel

theorem decode (M:F→ℕ) (Q:M 0+M 1+M 2=9) (j:F):Zebra.entry (Zebra.code M) j=M j:=by
  have K:(10000*M 0+100*M 1+M 2)/100=100*M 0+M 1:=by omega
  rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>
    simp [Zebra.code,Zebra.entry,K,show (2:F)≠0 by decide,show (2:F)≠1 by decide] <;>omega

end Torus.Pencil.Arbor.Depth.Orchard
