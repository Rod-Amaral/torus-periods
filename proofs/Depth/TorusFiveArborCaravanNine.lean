import TorusFiveArborCaravanForce
namespace Torus.Pencil.Arbor.Depth.Caravan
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

abbrev fuel (M:F→F→ℕ) (A o:F):ℕ:=Jetty.tax (M (o+1) A)+Jetty.tax (M (o-1) A)

abbrev twin (M:F→F→ℕ) (A o:F) (k:ℕ):Prop:=∃e:F,o≠e ∧ k≤M e A

abbrev source (M:F→F→ℕ):Prop:=
  ∃A o:F,3≤M o A ∧
   ((sumcol M A=6 ∧ (5≤fuel M A o ∨ twin M A o 3)) ∨
    (sumcol M A=5 ∧ (4≤fuel M A o ∨
      (twin M A o 2 ∧ ∃B l:F,sumcol M B=4 ∧ 3≤M l B))))

abbrev nine (M:F→F→ℕ):Prop:=
  Matrix.label (sumcol M)∈Matrix.labels ∧
  (∀B o:F,sumcol M B=4 → 3≤M o B → ∃C:F,sumcol M C=0) ∧
  (∀A B o:F,sumcol M A=6 → 2≤sumcol M B → sumcol M B≤M o B → ∃v:F,3≤M v A) ∧
  ((∃A o:F,3≤M o A) → source M)

abbrev under (M:F→F→ℕ):Prop:=
  (∀j u:F,0<M j u → Matrix.rays M j u 1≤3 ∧ Matrix.rays M j u 2≤3) ∧
  ∀u:F,sumcol M u≤6

set_option maxHeartbeats 24000000

theorem finite_nine:∀a b c d e f:F,let A:=tri a b c
    let B:=tri d e f
    let M:=fun j=>count (A j) (B j)
    under M → nine M:=by decide +kernel

end Torus.Pencil.Arbor.Depth.Caravan
