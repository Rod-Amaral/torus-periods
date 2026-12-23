import TorusFiveArborLindenTogether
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

theorem matchMass (G:Cypress.Span z i l) (A:F) (P:Present 3 5 (paint z l) A):
    ∃v:ℤ,groupSize 3 5 (paint z i) A+groupSize 3 5 (paint z l) A≤
      #((range (3^6)).filter fun x=>(3:ℤ)^4∣z x-v):=by
  obtain ⟨y,Y,U⟩:=P
  let f:ℕ→F:=fun x=>if (3:ℤ)^4∣z x-z (put l y) then 0 else 1
  have B (s:F) (H:s=i ∨ s=l):groupSize 3 5 (paint z s) A≤groupSize 3 5 (f ∘ put s) 0:=by
    apply card_le_card
    intro x X
    obtain ⟨W,C⟩:=mem_filter.mp X
    have V:(3:ℤ)^3∣z (put s x)-z (put l y):=by
      rcases H with E|E
      · subst s;exact G.symm.sync _ Y _ (mem_range.mp W)
      subst s
      simpa only [sub_sub_sub_cancel_right] using
        dvd_sub (G.sync 0 (by decide) _ (mem_range.mp W)) (G.sync 0 (by decide) _ Y)
    have D:=equal_tint (p:=3) (m:=3) V (C.trans U.symm)
    exact mem_filter.mpr ⟨W,by simpa [f] using D⟩
  refine ⟨z (put l y),le_trans ?_ (show groupSize 3 6 f 0≤_ from ?_)⟩
  · rw [row_sum (i:=i) 5 _ 0 (sub_ne_zero.mpr G.ne).symm,add_sub_cancel]
    exact Nat.add_le_add (B i (Or.inl rfl)) ((B l (Or.inr rfl)).trans (Nat.le_add_right _ _))
  apply card_le_card
  intro x X
  obtain ⟨W,C⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨W,by simpa [f] using C⟩

end Torus.Pencil.Arbor.Depth.Linden
