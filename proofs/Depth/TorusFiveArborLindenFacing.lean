import TorusFiveArborLindenDetect
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.Cypress

theorem match_full (G:Cypress.Span z i l) (T:Active (root 3 z))
    (M:Orchard.Mixed 4 (paint z i)) (D:Solid 3 5 (paint z l) A):
    108≤groupSize 3 5 (paint z i) A:=by
  have E:=side G T
  obtain ⟨h,B,C,N,J,V,W,X,Y⟩:=E.choice M
  have K:A=B:=by
    by_contra Q
    have R:=div_ne_zero (sub_ne_zero.mpr Q) (sub_ne_zero.mpr G.ne)
    apply E.detect M N J V W X Y R
    intro x U L
    have H:=spanCharge G U L (B:=A) (div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne)).symm R
    rw [full_size D] at H
    norm_num only [Nat.reducePow] at H
    omega
  subst B
  have P:=E.portion (h+1) A
  have Q:=E.portion (h-1) A
  unfold Matrix.matrix at J V W
  rw [row_sum (i:=h) 4 _ A zero_ne_one]
  omega

theorem facing (G:Cypress.Span z i l) (T:Active (root 3 z))
    (D:Solid 3 5 (paint z l) A):108≤groupSize 3 5 (paint z i) A:=by
  by_cases M:Orchard.Mixed 4 (paint z i)
  · exact match_full G T M D
  unfold Orchard.Mixed at M
  push Not at M
  obtain ⟨h,B,V⟩:=M
  have W:Solid 3 4 (paint z l ∘ put (0:F)) A:=fun _ U=>D _ (put_lt (0:F) U)
  have E:=same G T V W
  subst B
  exact le_trans (by decide:108≤189) ((side G T).major V)

end Torus.Pencil.Arbor.Depth.Linden
