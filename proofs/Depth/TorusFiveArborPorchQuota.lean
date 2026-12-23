import TorusFiveArborPorchSpread
namespace Torus.Pencil.Arbor.Depth.Porch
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
variable {b₁' b₂' t₁ t₂ : F}

theorem pay (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (Q:5≤matrix f 2 i A) (S:3≤matrix (f ∘ put i) 1 o A) (E:busy (matrix f 2) i A):
    sumcol (matrix f 2) A≤9+matrix f 2 i A ∧
    (4≤fuel (matrix (f ∘ put i) 1) A o → sumcol (matrix f 2) A≤6+matrix f 2 i A):=by
  have P:Solid 3 1 ((f ∘ put i) ∘ put o) A:=Groups.enough S
  have V:=G.charge W P E
  change 3*fuel (matrix (f ∘ put i) 1) A o+_≤_ at V
  have L:3≤fuel (matrix (f ∘ put i) 1) A o:=by
    unfold matrix at Q
    rw [row_sum (i:=o) 1 (f ∘ put i) A zero_ne_one,full_size P] at Q
    unfold fuel matrix tax
    norm_num only [pow_one] at Q
    omega
  omega

theorem two_only (M:matrix f 2 l B=3) (N:matrix f 2 l C₀=6):
    Binary 2 (f ∘ put l) B C₀:=by
  intro x X
  have P:=Caravan.shifted (f ∘ put l) 2 B
  have V:0<groupSize 3 2 (f ∘ put l) ((f ∘ put l) x):=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,rfl⟩⟩
  have K:C₀≠B:=by intro H;rw [H] at N;omega
  have J:∀u v:F,u≠v → u=v+1 ∨ u=v-1:=by decide
  by_cases L:(f ∘ put l) x=B
  · exact Or.inl L
  right
  norm_num only [Nat.reducePow] at P
  unfold matrix at M N
  rcases J _ _ K with rfl|rfl <;> rcases J _ _ L with Y|Y <;> rw [Y] at V ⊢ <;> omega

theorem each (M:matrix f 2 l B=3) (N:matrix f 2 l C₀=6)
    (Z:∀v:F,3≤matrix (f ∘ put l) 1 v C₀ → False):
    ∀o:F,∃y:ℕ,y<3^2 ∧ (y:F)=o ∧ f (put l y)=B:=by
  intro o
  have U:¬Solid 3 1 ((f ∘ put l) ∘ put o) C₀:=fun S=>Z o (full_size S).ge
  unfold Solid at U
  push Not at U
  obtain ⟨u,Y,D⟩:=U
  exact ⟨put o u,put_lt o Y,put_cast _ _,(two_only M N _ (put_lt o Y)).resolve_right D⟩

end Torus.Pencil.Arbor.Depth.Porch
