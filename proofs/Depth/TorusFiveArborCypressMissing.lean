import TorusFiveArborCypressLarge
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

theorem Span.missing (G:Span z i l) (D:Lane (child z i) (paint z i)):
    ∃A:F,¬Present 3 5 (paint z l) A:=by
  by_contra! R
  obtain ⟨A,h,u,v,N,V,B⟩:=D.fork
  have P:=G.shared D (R A)
  have W:Covers (paint z l) A:=fun _ _=>R _
  exact clash (D.good.restrict h) (D.tint.down D.good.lip h) (D.quiet h)
    (Or.inl (smaller D.good.lip P h)) (G.low W h) N V B

theorem two (E:∃A:F,¬Present 3 5 f A):∃A B:F,A≠B ∧ Binary 5 f A B:=by
  obtain ⟨C,Q⟩:=E
  refine ⟨C+1,C-1,(show ∀C:F,C+1≠C-1 by decide) C,?_⟩
  intro x X
  have V:f x≠C:=fun J=>Q ⟨x,X,J⟩
  exact (show ∀A C:F,A ≠ C → A=C+1 ∨ A=C-1 by decide) _ _ V

theorem larger (E:∃A:F,¬Present 3 5 f A):
    ∃A B:F,A≠B ∧ Binary 5 f A B ∧ 108<groupSize 3 5 f A:=by
  obtain ⟨A,B,N,T⟩:=two E
  have U:=T.total N
  by_cases K:108<groupSize 3 5 f A
  · exact ⟨A,B,N,T,K⟩
  exact ⟨B,A,N.symm,(fun x X=>(T x X).symm),by norm_num at U;omega⟩

end Torus.Pencil.Arbor.Depth.Cypress
