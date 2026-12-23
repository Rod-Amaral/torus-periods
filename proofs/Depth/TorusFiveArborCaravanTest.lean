import TorusFiveArborCaravanFacts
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
set_option maxHeartbeats 32000000

abbrev busy (M:F→F→ℕ) (i A:F):Prop:=0<Matrix.rays M i A 1 ∧ 0<Matrix.rays M i A 2

abbrev allowed (M:F→F→ℕ):Prop:=
  (∀A:F,sumcol M A≤13) ∧
  ∀i A:F,0<M i A → Matrix.rays M i A 1≤9 ∧ Matrix.rays M i A 2≤9

abbrev channels (i A:F) (P:F→F→F→F→Prop):Prop:=
  ∀s t:F,s≠0 → t≠0 → P (i+s) (A+t) (i-s) (A-t)

abbrev crosses (M:F→F→ℕ) (i A:F):Prop:=
  busy M i A → channels i A (fun l B h C=>4≤M l B → 4≤M h C → False)

abbrev few (M:F→F→ℕ) (i A:F):Prop:=
  M i A=6 → busy M i A → ∃j:F,M j A<3

abbrev fives (M:F→F→ℕ) (i A:F):Prop:=
  channels i A (fun l B h C=>0<M h C → M l B=4 → ∃v:F,M l v=0) ∧
  ∃B:F,M i B=4 ∧ crosses M i B

abbrev sixes (M:F→F→ℕ) (i A:F):Prop:=
  channels i A (fun l B h C=>0<M h C → 2≤M l B → M l B≤3 → ∀v:F,few M l v)

abbrev verdict (M:F→F→ℕ):Prop:=
  (∀A:F,2≤sumcol M A) ∧
  ∀i A:F,5≤M i A → busy M i A ∧
    (crosses M i A →
      ((M i A=5 → 11<sumcol M A ∧ ¬fives M i A) ∧
       (M i A=6 → few M i A → 9<sumcol M A ∧ ¬sixes M i A)))

theorem finite_test:∀a∈Matrix.labels,∀b∈Matrix.labels,∀c∈Matrix.labels,
    allowed (field3 a b c) → verdict (field3 a b c):=by decide +kernel

end Torus.Pencil.Arbor.Depth.Caravan
