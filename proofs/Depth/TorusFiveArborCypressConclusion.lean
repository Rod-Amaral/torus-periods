import TorusFiveArborCypressDual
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

def Fixed81 (z:ℕ→ℤ) (i:F) := ∃h A:F,Solid 3 4 (paint z i ∘ put h) A

def Fixed243 (z:ℕ→ℤ) (i:F) := ∃A:F,Solid 3 5 (paint z i) A

theorem Span.paired (G:Span z i l) (T:Active (root 3 z)):
    Fixed243 z i ∨ Fixed243 z l ∨ (Fixed81 z i ∧ Fixed81 z l):=by
  rcases G.some (no_second G.good.lip G.good.free T i) with U|U
  · rcases G.symm.some (no_second G.good.lip G.good.free T l) with V|V
    · exact Or.inr (Or.inr ⟨U,V⟩)
    exact Or.inl V
  exact Or.inr (Or.inl U)

theorem split729 (H:Feasible 3 6 14 z) (T:Active (root 3 z)):
    ∃i l:F,l≠i ∧ (∀x<3^5,∀y<3^5,(3:ℤ)^3∣z (put l y)-z (put i x)) ∧
      (Fixed243 z i ∨ Fixed243 z l ∨ (Fixed81 z i ∧ Fixed81 z l)):=by
  obtain ⟨i,l,N,v,W⟩:=Fuse.Arbor.twin729 H T
  have P:Span z i l:=by
    refine ⟨H,N,?_⟩
    intro x X y Y
    exact Int.modEq_iff_dvd.mp ((W i (Or.inl rfl) _ X).trans (W l (Or.inr rfl) _ Y).symm)
  exact ⟨i,l,N,P.sync,P.paired T⟩

end Torus.Pencil.Arbor.Depth.Cypress
