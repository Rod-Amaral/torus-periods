import TorusFiveArborShuttleForce
namespace Torus.Pencil.Arbor.Depth.Shuttle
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

theorem unique_label (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 4 ((f ∘ put i) ∘ put l) A B) (N:A≠B)
    (P:busy (matrix (f ∘ put i) 4) l A) (Q:busy (matrix (f ∘ put i) 4) l B)
    (K:matrix (f ∘ put i) 4 (l+1) A=0) (L:matrix (f ∘ put i) 4 (l-1) A=0)
    (J:0<matrix (f ∘ put i) 4 (l+1) (A+1))
    (W:0<matrix (f ∘ put i) 4 (l-1) (A-1)):False:=by
  have U:=neither H T V N P Q
  have D:=clear81 H T V N P Q
  have G:=H.restrict i
  have E:=T.down H.lip i
  have M (r:F) (R:r≠0):Matrix.rays (matrix (f ∘ put i) 4) l A r≤81:=
    Matrix.rays_bound G E (lt_trans (by decide:0<27) U) R
  have Y (j:F):matrix (f ∘ put i) 4 j A + matrix (f ∘ put i) 4 j (A+1)+
      matrix (f ∘ put i) 4 j (A-1)=81:=shifted ((f ∘ put i) ∘ put j) 4 A
  have F₁:∀r:F,r≠0 →  Matrix.rays (matrix (f ∘ put i) 4) l A r=3^4:=by
    intro r R
    have H₁:=Y (l+1)
    have H₂:=Y (l-1)
    have H₃:=M 1 (by decide)
    have H₄:=M (-1) (by decide)
    unfold Matrix.rays at H₃ H₄ ⊢
    rw [←sub_eq_add_neg,sub_neg_eq_add] at H₄
    rcases (show ∀r:F,r≠0 → r=1 ∨ r= -1 by decide) r R with rfl|rfl
    · omega
    rw [←sub_eq_add_neg,sub_neg_eq_add]
    omega
  exact forbid_both (m:=3) G E F₁ V D U (by decide:(1:F)≠0) J W

end Torus.Pencil.Arbor.Depth.Shuttle
