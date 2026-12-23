import TorusFiveArborPillarSigns
namespace Torus.Pencil.Arbor.Depth.Pillar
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

def seen (M:F→F→ℕ) (i A:F):Bool:=decide (0<M i A)

theorem at_point (X:x<3^m) (C:f (put i x)=A):seen (matrix f m) i A=true:=by
  unfold seen
  apply decide_eq_true
  unfold matrix groupSize
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,C⟩⟩

theorem see_busy (V:sight (seen M) i A):busy M i A:=by
  have P (r:F) (R:r≠0):0<Matrix.rays M i A r:=by
    have :=V r R
    simp only [seen,decide_eq_true_eq] at this
    unfold Matrix.rays
    omega
  exact ⟨P 1 (by decide),P 2 (by decide)⟩

theorem tricolor243 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (i A:F):
    0<groupSize 3 5 (f ∘ put i) A:=by
  change 0<matrix f 5 i A
  suffices G:seen (matrix f 5) i A=true by simpa [seen] using G
  apply signs
  · intro j u
    have X:¬Solid 3 5 (f ∘ put j) u:=fun S=>no81 H T (i:=j) (h:=0) (A:=u)
      (fun x X=>S _ (put_lt 0 X))
    unfold Solid at X
    push Not at X
    obtain ⟨x,Y,K⟩:=X
    exact ⟨_,K,at_point Y rfl⟩
  intro j u v N K P Q
  exact no_pair H T (i:=j) (fun x X=>K _ (at_point X rfl)) N (see_busy P) (see_busy Q)

end Torus.Pencil.Arbor.Depth.Pillar
