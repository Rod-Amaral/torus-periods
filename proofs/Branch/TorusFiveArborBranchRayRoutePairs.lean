import TorusFiveArborBranchRayRouteOpen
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


abbrev paint (z:ℕ→ℤ) (g:ℕ→F) (A i:F):F→F→ℕ:=
  table 1 3 (child z i) (g ∘ put i) A

theorem Crown.simple_pairs (G:Crown z g A) (Q:simple (matrix g 2) A) (i h:F):
    ∃u:F,paint z g A i h u=2:=by
  let M:=matrix (g ∘ put i) 1
  have K (j:F):M j (A+1)+M j (A-1)=1:=by
    have V:=three_labels ((g ∘ put i) ∘ put j) 1 A one_ne_zero
    have U:=G.two i j
    unfold M matrix at *
    norm_num only [pow_one] at V;omega
  have L (j u:F) (N:matrix g 2 i u=0):M j u=0:=by
    unfold M matrix at *
    rw [row_sum (i:=j) 1 _ _ zero_ne_one] at N
    omega
  have P:Peak.Both M h A:=by
    unfold Peak.Both Matrix.rays
    rw [show (2:F)= -1 by decide,←sub_eq_add_neg,sub_neg_eq_add]
    have :=K (h+1);have :=K (h-1)
    rcases Q i with D|D <;>have :=L (h+1) _ D <;>have :=L (h-1) _ D <;>omega
  have H:=G.basin.good
  exact mark_pair (H.restrict i).lip
    (pair_rise (H.restrict i) (G.basin.color.down H.lip i) P) (G.two i h)

theorem Crown.painted (G:Crown z g A) (R:r≠0) (D:0<paint z g A i h U₀):
    Matrix.rays (matrix g 2) i A r + 3*Matrix.rays (paint z g A i) h U₀ r≤9:=by
  have H:=G.basin.good
  have T:=G.basin.color
  obtain ⟨x,X,C,V⟩:=price (H.restrict i).lip (T.down H.lip i) r D
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 V) _) (limit H T R X C)

end Torus.Pencil.Arbor.Depth.BranchRay.Route
