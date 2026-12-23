import TorusFiveArborFibreExact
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

theorem pay_shift (L:Lip 3 z) (Q:Quiet 3 m z) (X:x<3^m) (b D:ℕ):
    need m b D (Tree.cut 3 m z) x≤need m b (D+1) z x:=by
  unfold need Duet.late Reserve.spare
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [←Nat.add_assoc,shift_load L Q _ _ X]
  exact Nat.add_le_add_left (gap_shift L Q X (w.1+D) w.2) _

theorem initial (H:Feasible 3 3 (7+D) z) (S:Silent 3 2 D z):
    ∃x<27,73≤need 3 3 D z x:=by
  induction D generalizing z with
  | zero=>
    obtain ⟨x,X,W⟩:=Wave.minimal_27 H
    have V:=atom_total H.lip 2 3 x
    refine ⟨x,X,?_⟩
    unfold need Duet.late Reserve.spare
    unfold waste at W
    simp only [Nat.add_zero] at *
    norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub] at V W ⊢
    omega
  | succ D ih=>
    have Q:Quiet 3 3 z:=fun _ X _ R=>S _ X 0 (Nat.succ_pos _) _ (mem_units.mp R)
    have T:Silent 3 2 D (Tree.cut 3 3 z):=by
      intro x X d K r R
      rw [←shift_load H.lip Q d r X]
      exact S x X _ (by omega) r R
    obtain ⟨x,X,W⟩:=ih (H.cut Q) T
    exact ⟨x,X,W.trans (pay_shift H.lip Q X 3 D)⟩

end Torus.Pencil.Arbor.Depth.Cypress
