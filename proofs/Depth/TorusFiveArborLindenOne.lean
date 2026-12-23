import TorusFiveArborLindenMajor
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

theorem spanCharge (G:Cypress.Span z i l) (X:x<3^5) (C:paint z i x=A)
    (Q:B-A=r*(l-i)) (R:r≠0):
    groupSize 3 5 (paint z l) B+3*load 5 3 r (child z i) x≤243:=by
  have K:=load_any (d:=3) G.good.free (put_lt i X) R
  rw [load_step G.good.lip] at K
  refine le_trans (Nat.add_le_add_right ?_ _) K
  unfold cross
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
  rw [sum_boole,Nat.cast_id]
  apply Finset.card_le_card
  intro y Y
  obtain ⟨W,L⟩:=mem_filter.mp Y
  refine mem_filter.mpr ⟨W,G.ne,match_digit (G.sync _ X _ (mem_range.mp W)) ?_⟩
  change paint z l y - paint z i x=_
  rw [C,L,Q]

theorem singleCap (G:Cypress.Span z i l) (V:Solid 3 5 (paint z i) A) (N:B≠A):
    groupSize 3 5 (paint z l) B≤120:=by
  have P:Prefix 3 5 3 (child z i):=by
    intro x X y Y
    exact (G.colors.diff X Y).mp ((V x X).trans (V y Y).symm)
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr G.ne)
  obtain ⟨x,X,L⟩:=half (G.good.restrict i) P (by decide) (by decide) R
  have K:=spanCharge G X (V x X) (B:=B) (div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne)).symm R
  dsimp [r] at L
  omega

end Torus.Pencil.Arbor.Depth.Linden
