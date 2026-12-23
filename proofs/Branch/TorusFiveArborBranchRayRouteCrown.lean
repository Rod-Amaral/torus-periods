import TorusFiveArborBranchRayRouteRays
namespace Torus.Pencil.Arbor.Depth.BranchRay.Route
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


structure Crown (z:ℕ→ℤ) (g:ℕ→F) (A:F):Prop where
  basin:Basin z g
  size:groupSize 3 3 g A=18
  below:Peak.Below z g A

def simple (M:F→F→ℕ) (u:F):Prop:=∀i:F,M i (u+1)=0 ∨ M i (u-1)=0
def regular (M:F→F→ℕ) (u:F):Prop:=∀i:F,Matrix.rays M i u 1=3 ∧ Matrix.rays M i u 2=3

theorem Crown.form (G:Crown z g A):Tip (matrix g 2) A:=
  (menu G.basin).2 A ((matrix_sum _ 2 _).symm.trans G.size)

theorem Crown.sum (G:Crown z g A) (i:F):
    matrix g 2 i (A+1)+matrix g 2 i (A-1)=3:=by
  have E:=three_labels (g ∘ put i) 2 A one_ne_zero
  have W:=G.form.1 i
  unfold matrix at *
  norm_num only [Nat.reducePow] at E
  omega

theorem Crown.per (G:Crown z g A) (i:F):
    Matrix.rays (matrix g 2) i A 1+Matrix.rays (matrix g 2) i A 2=6:=by
  unfold Matrix.rays
  rw [show (2:F)= -1 by decide,←sub_eq_add_neg,sub_neg_eq_add]
  have :=G.sum (i+1);have :=G.sum (i-1);omega

theorem Crown.regular (G:Crown z g A) (Q:¬simple (matrix g 2) A):
    Route.regular (matrix g 2) A ∧ ∃v:F,groupSize 3 3 g v=3:=by
  have K:=G.form.2.resolve_left Q
  constructor
  · intro i
    have B₁:=G.per i
    have B₂:Matrix.rays (matrix g 2) i A 1=3:=by
      unfold Matrix.rays
      rw [(K (i+1)).1,(K (i-1)).2.1]
      exact G.sum 0
    omega
  have D:=G.sum 0
  have E:=K 0
  rcases (show matrix g 2 0 (A+1)=1 ∨ matrix g 2 0 (A-1)=1 by omega) with L|L
  · refine ⟨A+1,?_⟩
    rw [matrix_sum g 2,sumcol,(K 1).1,(K 2).1,L]
  refine ⟨A-1,?_⟩
  rw [matrix_sum g 2,sumcol,(K 1).2.1,(K 2).2.1,L]

theorem Crown.some (G:Crown z g A):∃i:F,Both (matrix g 2) i A:=by
  have N:Matrix.rays (matrix g 2) 0 A 1+Matrix.rays (matrix g 2) 1 A 1+
      Matrix.rays (matrix g 2) 2 A 1=9:=by
    simp only [Matrix.rays,zero_add,sub_self,show (0:F)-1=2 by decide,
      show (1:F)+1=2 by decide,show (2:F)+1=0 by decide,show (2:F)-1=1 by decide]
    have :=G.sum 0;have :=G.sum 1;have :=G.sum 2;omega
  by_contra! L
  have D (i:F):Matrix.rays (matrix g 2) i A 1=0 ∨ Matrix.rays (matrix g 2) i A 1=6:=by
    have :=G.per i;have X:=L i;unfold Peak.Both at X;omega
  rcases D 0 with P|P <;>rcases D 1 with Q|Q <;>rcases D 2 with R|R <;>omega

theorem Crown.two (G:Crown z g A) (i h:F):matrix (g ∘ put i) 1 h A=2:=by
  have Q:groupSize 3 2 (g ∘ put i) A=6:=G.form.1 i
  have K (j:F):groupSize 3 1 ((g ∘ put i) ∘ put j) A≤2:=
    (G.basin.table (mixed G.basin) i).2.1 j A
  rw [row_sum (i:=h) _ _ _ zero_ne_one] at Q
  unfold matrix
  have :=K h;have :=K (h+1);have :=K (h-1);omega

end Torus.Pencil.Arbor.Depth.BranchRay.Route
