import TorusFiveArborLandingConclusion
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

abbrev Bridge (M:F→F→ℕ) (i A:F):Prop:=
  ∀l h:F,l≠i → h≠i → l≠h → M l A<3 →
    5≤M h A ∧ 4≤Matrix.rays M h A 1 ∧ 4≤Matrix.rays M h A 2

structure SixCase (M:F→F→ℕ) (i A:F):Prop where
  active:busy M i A
  low:12≤sumcol M A
  high:sumcol M A≤15
  other:∃B:F,B≠A ∧ 10≤sumcol M B
  bridge:Bridge M i A

abbrev NoSix (f:ℕ→F):Prop:=
  ∀l B v:F,matrix f 2 l B=6 → 3≤matrix (f ∘ put l) 1 v B → False

abbrev Support (f:ℕ→F) (i A o:F):Prop:=
  4≤fuel (matrix (f ∘ put i) 1) A o ∨
    (Caravan.twin (matrix (f ∘ put i) 1) A o 2 ∧
    ∃B v:F,matrix f 2 i B=4 ∧ 3≤matrix (f ∘ put i) 1 v B)

structure FiveCase (f:ℕ→F) (i A o:F):Prop where
  active:busy (matrix f 2) i A
  low:11≤sumcol (matrix f 2) A
  high:sumcol (matrix f 2) A≤14
  other:∃B:F,B≠A ∧ 12≤sumcol (matrix f 2) B
  thirteen:sumcol (matrix f 2) A≤13 → ∃B:F,B≠A ∧ 13≤sumcol (matrix f 2) B
  bridge:Bridge (matrix f 2) i A
  partner:sumcol (matrix f 2) A≤12 → fuel (matrix (f ∘ put i) 1) A o<4 →
    ∃B v l:F,B≠A ∧ matrix f 2 i B=4 ∧ 3≤matrix (f ∘ put i) 1 v B ∧
      busy (matrix f 2) i B ∧ 14≤sumcol (matrix f 2) B ∧ l≠i ∧ matrix f 2 l B=6 ∧
      busy (matrix f 2) l B

end Torus.Pencil.Arbor.Depth.Porch
