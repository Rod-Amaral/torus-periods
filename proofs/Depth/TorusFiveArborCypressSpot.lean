import TorusFiveArborCypressWeight
namespace Torus.Pencil.Arbor.Depth.Cypress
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}

def Spot (f:ℕ→F):Prop :=
  ∃i A B:F,A≠B ∧ 54≤Matrix.matrix f 4 i A ∧
    0<Matrix.matrix f 4 (i+1) A ∧ 0<Matrix.matrix f 4 (i-1) A ∧
    0<Matrix.matrix f 4 (i+1) B ∧ 0<Matrix.matrix f 4 (i-1) B

theorem Lane.force (G:Lane z f) (C:F) (N:A≠B)
    (J:54≤Matrix.matrix f 4 (i+1) A) (L:54≤Matrix.matrix f 4 (i-1) B)
    (P:0<Matrix.matrix f 4 i C):C=A ∨ C=B:=by
  by_contra! R
  have E:=Matrix.rays_bound G.good G.tint P (sub_ne_zero.mpr R.1.symm)
  have K:C-(A-C)=B:=(show ∀A B C:F,A ≠ B → C ≠ A → C ≠ B → C-(A-C)=B by decide)
    A B C N R.1 R.2
  unfold Matrix.rays at E
  rw [add_sub_cancel,K] at E
  omega

theorem Lane.twins (G:Lane z f) (N:A≠B) (J:54≤Matrix.matrix f 4 i A)
    (L:54≤Matrix.matrix f 4 (i+1) B) (M:54≤Matrix.matrix f 4 (i-1) B):
    Spot f:=by
  obtain ⟨C,V,Z⟩:=G.extra (i+1) B
  obtain ⟨D,W,Y⟩:=G.extra (i-1) B
  have R:i+1+1=i-1:=(show ∀i:F,i+1+1=i-1 by decide) i
  have S:i-1-1=i+1:=(show ∀i:F,i-1-1=i+1 by decide) i
  have Q:C=A:=(G.force C (i:=i+1) N.symm (by rw [R];exact M)
    (by rw [add_sub_cancel_right];exact J) Z).resolve_left V
  have T:D=A:=(G.force D (i:=i-1) N (by rw [sub_add_cancel];exact J)
    (by rw [S];exact L) Y).resolve_right W
  subst C D
  exact ⟨i,A,B,N,J,Z,Y,by omega,by omega⟩

end Torus.Pencil.Arbor.Depth.Cypress
