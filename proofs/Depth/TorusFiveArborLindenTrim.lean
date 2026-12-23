import TorusFiveArborLindenBox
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

theorem trim {ι:Type} [Fintype ι] [DecidableEq ι] (H:ℕ) (g:ι→ℕ→ι)
    (S:ι→Finset ℕ) (size:∀i,H≤#(S i))
    (low:∀i:ι,∀x∈S i,
      2*(∑l:ι,∑y∈S l,if l≠i ∧ g l y=g i x then 1 else 0 : ℕ)<H)
    (i l:ι) (x:ℕ) (X:x∈S i) (y:ℕ) (Y:y∈S l) (E:g l y=g i x):l=i:=by
  by_contra N
  have K:0<H:=lt_of_le_of_lt (Nat.zero_le _) (low i _ X)
  have pick (j:ι):∃T:Finset ℕ,T⊆S j ∧ #T=H ∧ (j=i→x∈T) ∧ (j=l→y∈T):=by
    by_cases U:j=i
    · subst j
      obtain ⟨T,P,Q,W⟩:=exists_subsuperset_card_eq (singleton_subset_iff.mpr X)
        (by rw [card_singleton];omega) (size i)
      exact ⟨T,Q,W,fun _=>singleton_subset_iff.mp P,fun J=>False.elim (N J.symm)⟩
    by_cases V:j=l
    · subst j
      obtain ⟨T,P,Q,W⟩:=exists_subsuperset_card_eq (singleton_subset_iff.mpr Y)
        (by rw [card_singleton];omega) (size l)
      exact ⟨T,Q,W,fun J=>False.elim (U J),fun _=>singleton_subset_iff.mp P⟩
    obtain ⟨T,Q,W⟩:=exists_subset_card_eq (size j)
    exact ⟨T,Q,W,fun J=>False.elim (U J),fun J=>False.elim (V J)⟩
  choose T P Q U V using pick
  apply N
  apply boxes H g T Q _ i l x (U i rfl) y (V l rfl) E
  intro j u D
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (low j u (P j D))
  apply sum_le_sum
  intro k _
  exact sum_le_sum_of_subset_of_nonneg (P k) (fun _ _ _=>Nat.zero_le _)

end Torus.Pencil.Arbor.Depth.Linden
