import TorusFiveArborBowerLocal
namespace Torus.Pencil.Arbor.Depth.Bower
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
open Torus.Pencil.Arbor.Depth.Pillar
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}
open Torus.Pencil.Arbor.Depth.Shuttle
open Torus.Pencil.Arbor.Depth.BranchRay.Fern

theorem neighbors28 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (Q:matrix (f ∘ put i) 4 l C₀=0) (X:A≠C₀):
    28≤matrix (f ∘ put i) 4 l A:=by
  obtain ⟨u,v,N,L⟩:=missing_pair Q
  have E (w:F) (P:0<matrix (f ∘ put i) 4 l w):w≠C₀:=by rintro rfl;omega
  have J:=(binary81 H T L N).2.1
  have K:=(binary81 H T L.swap N.symm).2.1
  rcases (show ∀a b c d:F,a≠b→c≠d→c≠b→d≠b→a=c∨a=d by decide) A C₀ u v X N
    (E _ (by omega)) (E _ (by omega)) with rfl|rfl <;> assumption

theorem large_dir (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (D:54≤matrix (f ∘ put i) 4 l A) (R:r≠0):
    0<Matrix.rays (matrix (f ∘ put i) 4) l A r:=by
  by_contra! L
  unfold Matrix.rays at L
  have W:=(show ∀a u:F,u≠0→a-u≠a+u by decide) A r R
  have K:=neighbors28 H T (i:=i) (l:=l+1) (C₀:=A+r) (by omega) W
  have J:=neighbors28 H T (i:=i) (l:=l-1) (C₀:=A-r) (by omega) W.symm
  have B:=Matrix.rays_bound (H.restrict i) (T.down H.lip i) (i:=l+1) (A:=A-r)
    (show 0<matrix (f ∘ put i) 4 (l+1) (A-r) by omega) (neg_ne_zero.mpr R)
  rw [Matrix.rays,(show ∀l:F,l+1+1=l-1 by decide) l,
    (show ∀a r:F,a-r+ -r=a+r by decide) A r,add_sub_cancel_right,
    sub_neg_eq_add,sub_add_cancel] at B
  norm_num only [Nat.reducePow] at B
  omega

theorem large_busy (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (D:54≤matrix (f ∘ put i) 4 l A):busy (matrix (f ∘ put i) 4) l A:=
  ⟨large_dir H T D (by decide),large_dir H T D (by decide)⟩

end Torus.Pencil.Arbor.Depth.Bower
