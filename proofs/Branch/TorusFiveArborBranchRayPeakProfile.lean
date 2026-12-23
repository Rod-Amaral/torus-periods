import TorusFiveArborBranchRayPeakSelect
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


theorem decode (g:ℕ→F):
    field3 (Matrix.label (matrix g 2 0)) (Matrix.label (matrix g 2 1))
      (Matrix.label (matrix g 2 2))=matrix g 2:=by
  have K (i:F):matrix g 2 i 0+matrix g 2 i 1+matrix g 2 i 2=9:=col_sum _ 2
  funext i u
  rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>
    simp [field3,digit_label _ (K 0),digit_label _ (K 1),digit_label _ (K 2),
      show (2:F)≠0 by decide,show (2:F)≠1 by decide]

theorem Basin.profile (G:Basin z g) (M:Mixed g):Chart (matrix g 2):=by
  have P:=finite_chart _ (G.table M 0).1 _ (G.table M 1).1 _ (G.table M 2).1
  rw [decode] at P
  apply P
  refine ⟨fun _ _ I=>⟨Matrix.rays_bound G.good G.color I one_ne_zero,
    Matrix.rays_bound G.good G.color I (by decide)⟩,?_⟩
  intro i u D E
  rcases E with E|E
  · exact G.upper M D one_ne_zero E
  exact G.upper M D (by decide:(2:F)≠0) E

theorem getHigh (M:F→F→ℕ):∃u:F,High M=sumcol M u:=by
  unfold High
  rcases max_choice (sumcol M 0) (max (sumcol M 1) (sumcol M 2)) with E|E
  · exact ⟨_,E⟩
  rw [E]
  rcases max_choice (sumcol M 1) (sumcol M 2) with K|K
  · exact ⟨_,K⟩
  exact ⟨_,K⟩

theorem getLow (M:F→F→ℕ):∃u:F,Low M=sumcol M u:=by
  unfold Low
  rcases min_choice (sumcol M 0) (min (sumcol M 1) (sumcol M 2)) with E|E
  · exact ⟨_,E⟩
  rw [E]
  rcases min_choice (sumcol M 1) (sumcol M 2) with K|K
  · exact ⟨_,K⟩
  exact ⟨_,K⟩

theorem Basin.limits (G:Basin z g) (M:Mixed g):
    9≤High (matrix g 2) ∧ High (matrix g 2)≤18 ∧ Low (matrix g 2)≤9:=by
  have K:=col_sum g 3
  change groupSize 3 (2+1) g 0+groupSize 3 (2+1) g 1+groupSize 3 (2+1) g 2=27 at K
  simp only [matrix_sum] at K
  have V:= (G.profile M).1
  have A:∀n∈chart,n≤1803:=by decide
  have D:=A _ V
  unfold High Low at *
  omega

theorem Basin.pick (G:Basin z g) (M:Mixed g) (L:High (matrix g 2)<18) (N:9≤groupSize 3 3 g A):
    ∃i:F,4≤matrix g 2 i A ∧ groupSize 3 3 g A≤3*matrix g 2 i A ∧ Both (matrix g 2) i A ∧
      PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  rw [matrix_sum g 2] at N ⊢
  obtain ⟨i,r,R,D,K,E⟩:=(G.profile M).2.1 L A N
  refine ⟨i,D,K,?_⟩
  rcases E with E|E
  · exact ⟨Peak.power E R,G.tone M D R E⟩
  refine ⟨?_,G.gate_tone M R E⟩
  rcases E with ⟨D₁,D₂,_⟩
  unfold Both
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl
  · rw [show -(1:F)=2 by decide] at D₂;omega
  rw [show -(2:F)=1 by decide] at D₂;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
