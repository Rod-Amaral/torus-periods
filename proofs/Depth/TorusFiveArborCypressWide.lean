import TorusFiveArborCypressStar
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

theorem Span.wide (G:Span z i l) (T:Quiet 3 5 (child z i))
    (P:Orchard.Mixed 4 (paint z i)) (B:∀A:F,¬Solid 3 5 (paint z l) A):
    Lane (child z i) (paint z i):=by
  refine ⟨G.good.restrict i,T,G.colors,P,?_⟩
  intro A d L K
  have E:=B A
  unfold Solid at E
  push Not at E
  obtain ⟨y,Y,W⟩:=E
  let r:=(paint z l (y)-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr W) (sub_ne_zero.mpr G.ne)
  obtain rfl:d=3:=by omega
  refine ⟨r,R,?_⟩
  intro x X C
  apply G.hit R X C
  refine ⟨y,Y,?_⟩
  rw [show r*(l-i)=paint z l (y)-A from div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne),add_sub_cancel]

theorem covered (D:∀B:F,¬Solid 3 5 f B) (U:¬Present 3 5 f A):Covers f A:=by
  intro B Q
  by_contra K
  obtain ⟨C,V⟩:=(show ∀A B:F,B ≠ A → ∃C:F,∀u:F,u ≠ A → u ≠ B → u=C by decide) A B Q
  apply D C
  intro x X
  have E:f x≠A:=fun J=>U ⟨x,X,J⟩
  have L:f x≠B:=fun J=>K ⟨x,X,J⟩
  exact V _ E L

end Torus.Pencil.Arbor.Depth.Cypress
