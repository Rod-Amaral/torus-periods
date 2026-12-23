import TorusFiveArborCaravanNine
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

theorem of_nine (H:Feasible 3 2 (n+1) z) (T:Tint 3 2 (d+1) z g)
    (Q:∀A:F,groupSize 3 2 g A≤6):nine (matrix g 1):=by
  obtain ⟨a,b,K⟩:=row_data H T
  have U:=finite_nine (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at U
  dsimp only at U
  rw [←K] at U
  refine U ⟨fun j u I=>⟨Matrix.rays_bound H T I one_ne_zero,Matrix.rays_bound H T I (by decide)⟩,?_⟩
  intro u
  rw [←matrix_sum]
  exact Q u

theorem sum_nine (f:ℕ→F) (i:F):sumcol (matrix (f ∘ put i) 1)=matrix f 2 i:=
  funext fun _=>(matrix_sum _ 1 _).symm

theorem get_nine (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f) (i:F):
    nine (matrix (f ∘ put i) 1):=by
  have V:=G.down W i
  have U:=V.good
  rw [show 1+1+(D+2)=D+3+1 by omega] at U
  exact of_nine U V.tint (G.local_six W i)

theorem rows_of_layer (G:Layer 2 (b+1) D z f) (W:Orchard.Mixed 2 f) (i:F):
    Matrix.label (matrix f 2 i)∈Matrix.labels:=by
  rw [←sum_nine]
  exact (get_nine G W i).1

theorem labels_field (f:ℕ→F):
    field3 (Matrix.label (matrix f 2 0)) (Matrix.label (matrix f 2 1))
      (Matrix.label (matrix f 2 2))=matrix f 2:=by
  funext i A
  rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>
    simp only [field3,ite_true,ite_false,one_ne_zero,show (2:F)≠0 by decide,
      show (2:F)≠1 by decide] <;>exact digit_label _ (col_sum _ 2) _

end Torus.Pencil.Arbor.Depth.Caravan
