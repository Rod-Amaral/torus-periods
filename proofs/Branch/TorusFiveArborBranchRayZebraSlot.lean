import TorusFiveArborBranchRayZebraPair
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


theorem enough (H:Feasible 3 3 n z) (T:Tint 3 3 d z g)
    (X:x<3^2) (C:g (put i x)=A) (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (P:∀h:F,matrix (g ∘ put l) 1 h B≤1)
    (L:9<3*(matrix g 2 l B-1)+Matrix.rays (matrix g 2) l B r)
    (V:0<matrix g 2 l B):load 2 d r (child z i) x≤1:=by
  let S:Finset ℕ:=(range (3^2)).filter fun y=>g (put l y)=B
  have K:S.card=matrix g 2 l B:=rfl
  have V₁:0<S.card:=by omega
  obtain ⟨y,Y⟩:=card_pos.mp V₁
  obtain ⟨Y₁,C₁⟩:=mem_filter.mp Y
  have Y₂:y<3^2:=mem_range.mp Y₁
  have U:=Peak.limit H T R Y₂ C₁
  have D:load 2 d r (child z l) y < (S.erase y).card:=by
    rw [card_erase_of_mem Y,K]
    norm_num only [Nat.reducePow] at U;omega
  have Z:∃w∈S.erase y,wt 2 d r ((w:ℤ)-y) (child z l w-child z l y)=0:=by
    by_contra! N
    have B₁:(S.erase y).card≤load 2 d r (child z l) y:=calc
      _ = ∑_∈S.erase y,1:=by simp
      _ ≤ ∑w∈S.erase y,wt 2 d r ((w:ℤ)-y) (child z l w-child z l y):=
        sum_le_sum fun w W=>Nat.pos_of_ne_zero (N w W)
      _ ≤ _:=sum_le_sum_of_subset ((erase_subset y S).trans (filter_subset _ _))
    exact D.not_ge B₁
  obtain ⟨w,W,Z⟩:=Z
  obtain ⟨N,W⟩:=mem_erase.mp W
  obtain ⟨W₁,C₂⟩:=mem_filter.mp W
  have W₂:w<3^2:=mem_range.mp W₁
  apply two_slots H T X C I R E Y₂ W₂ C₁ C₂ _ Z
  obtain ⟨h,u,U₁,rfl⟩:=breakdown Y₂
  obtain ⟨k,v,V₂,rfl⟩:=breakdown W₂
  rw [put_cast,put_cast]
  intro Q
  subst k
  have P₁:=P h
  unfold matrix groupSize at P₁
  have J:u=v:=card_le_one.mp P₁ _ (mem_filter.mpr ⟨mem_range.mpr U₁,C₁⟩)
    _ (mem_filter.mpr ⟨mem_range.mpr V₂,C₂⟩)
  exact N (congrArg _ J.symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
