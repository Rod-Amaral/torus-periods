import TorusFiveArborBranchRayZebraFocus
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route


theorem diagonal_sum (M:F→F→ℕ) (R:r≠0) (K:∀i:F,M i 0+M i 1+M i 2=27):
    Matrix.diagonal M 0 r+Matrix.diagonal M 1 r+Matrix.diagonal M 2 r=81:=by
  unfold diagonal
  have :=K 0;have :=K 1;have :=K 2
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>
    simp only [zero_add,sub_self,show (0:F)-1=2 by decide,show (0:F)-2=1 by decide,
      show (1:F)+1=2 by decide,show (1:F)+2=0 by decide,
      show (2:F)+1=0 by decide,show (2:F)+2=1 by decide,
      show (1:F)-2=2 by decide,show (2:F)-1=1 by decide] <;> omega
theorem Focus.side (G:Focus z f A B i l r):Side (child z i) (sky z i) r:=by
  refine ⟨G.good,G.color,G.fee,G.sign,fun _ X=>G.edge X,?_⟩
  intro u
  have P:=diagonal_sum (matrix (sky z i) 3) G.sign (fun h=>col_sum (sky z i ∘ put h) 3)
  have :=G.diagonal 0;have :=G.diagonal 1;have :=G.diagonal 2
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;>omega

theorem Focus.cap (G:Focus z f A B i l r):groupSize 3 4 (f ∘ put l) B≤9:=by
  obtain ⟨u,D⟩:=G.side.shape 0
  have E:=G.side.ray 0 u
  obtain ⟨x,X,V⟩:=Peak.hit G.good.lip G.color (i:=0) (A:=u) (by omega) r
  have :=G.restrict X
  norm_num only [Nat.reduceAdd] at V;omega

theorem Focus.row (G:Focus z f A B i l r) (u:F):Route.table 4 5 z f A i u=27:=by
  rw [←G.side.total u]
  unfold Route.table matrix groupSize
  apply congrArg Finset.card
  apply filter_congr
  intro x X
  simp only [Function.comp_apply,mark_iff]
  exact and_iff_right (G.all x (mem_range.mp X))

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
