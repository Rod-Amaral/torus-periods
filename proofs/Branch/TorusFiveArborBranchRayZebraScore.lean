import TorusFiveArborBranchRayZebraSpent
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


theorem Side.shape (G:Side z g r) (i:F):∃u:F,matrix g 3 i u=3:=by
  have K:matrix g 3 i 0+matrix g 3 i 1+matrix g 3 i 2=27:=col_sum _ 3
  by_contra! L
  have P (u:F):matrix g 3 i u=12:=((G.form.1 i u).resolve_left (L u)).1
  rw [P,P,P] at K;omega

theorem Side.heavy (G:Side z g r) (u:F):∃i:F,matrix g 3 i u=12:=by
  have K:=G.form.2 u
  by_contra! L
  have P (i:F):matrix g 3 i u=3:=by
    rcases G.form.1 i u with D|⟨D,_⟩
    · exact D
    exact (L i D).elim
  rw [sumcol,P,P,P] at K;omega

theorem Side.opposite (G:Side z g r) (D:matrix g 3 i A=12):
    Matrix.rays (matrix g 3) i A (-r)=24:=by
  have Q:=G.ray i A
  have V:=G.total A
  rw [row_sum (i:=i) 3 _ _ zero_ne_one] at V
  have K₁:=three_labels (g ∘ put (i+1)) 3 A G.sign
  have K₂:=three_labels (g ∘ put (i-1)) 3 A G.sign
  unfold Matrix.rays matrix at *
  rw [←sub_eq_add_neg,sub_neg_eq_add]
  norm_num only [Nat.reducePow] at K₁ K₂
  omega

theorem ray_le (Q:0<M i A) (r:F):Matrix.rays M i A r≤peak M i r:=by
  have E:hit M i A r≤peak M i r:=by
    unfold peak top
    dsimp only
    rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl <;>omega
  rwa [hit,ite_eq_right (by omega)] at E

theorem Side.cost (G:Side z g r) (D:matrix g 3 i A=12):
    ∀x<3^3,(g ∘ put i) x=A → need 3 2 5 (child z i) x≤26:=by
  have Q:=G.opposite D
  intro x X C
  have V:=G.spent (i:=i) (A:=A) X C
  dsimp only at V
  rw [G.form.2,D] at V
  obtain ⟨u,U⟩:=G.shape i
  have L:=G.ray i u
  have :=ray_le (by rw [U];decide:0<matrix g 3 i u) r
  have :=ray_le (by rw [D];decide:0<matrix g 3 i A) (-r)
  omega

theorem Side.deep (G:Side z g r) (D:matrix g 3 i A=12):Gain 3 5 (child z i) (g ∘ put i) A:=by
  have K:=G.cell (le_of_eq D.symm) (by rw [G.opposite D];decide)
  exact K.deep D (G.cost D)

theorem Side.four (G:Side z g r) (D:matrix g 3 i A=12) (j:F):
    matrix (g ∘ put i) 2 j A=4:=by
  have K:=G.cell (le_of_eq D.symm) (by rw [G.opposite D];decide)
  rcases rich K.basin A ((col g i A).trans D) with V|⟨j,J,H⟩
  · exact (V j).1
  have B₁:Peak.Both (matrix (g ∘ put i) 2) j A:=by
    obtain ⟨v,V,B|B⟩:=H
    · exact Peak.power B V
    unfold Gate at B;omega
  obtain ⟨y,Y,C,W⟩:=K.price (by rw [J];decide) B₁ (warm K.basin (by omega) H)
  have :=G.cost D _ Y C
  have Z:groupSize 3 3 (g ∘ put i) A=12:=D
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
