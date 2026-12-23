import TorusFiveArborAtriumUnique
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {v₂:F→F→ℕ}

theorem enough_four (D:Rows54 (Matrix.next z i) U₀ V E₀)
    (Q:uniform54 (matrix (Matrix.next z i) 2)) (h:F):4≤num z i h V:=by
  obtain ⟨u,v,_,T⟩:=Q
  have P:=D.single h
  have L:0<matrix (Matrix.next z i) 2 h V:=by
    change 0<groupSize 3 (1+1) (Matrix.next z i ∘ put h) V
    rw [matrix_sum,sumcol]
    rcases (show ∀a:F,a=0 ∨ a=1 ∨ a=2 by decide) (E₀ h) with R|R|R <;> rw [R] at P <;> omega
  unfold num
  rw [T] at L ⊢
  split_ifs at * <;> omega

theorem fifteen (S:Solid 3 3 (f ∘ put i) A) (D:Rows54 (Matrix.next z i) U₀ V E₀):
    Mesh.cells z f A i U₀=15:=by
  rw [Mesh.cells_eq z S,matrix_sum,sumcol,D.five,D.five,D.five]

theorem same_five (G:Shell z f A B)
    (N:h≠i) (L:l≠i) (J:l≠h) (P:Mesh.cells z f A i U₀=15) (Q:Mesh.cells z f A h V=15):
    V=U₀:=by
  by_contra D
  obtain ⟨w,W,Y⟩:=(show ∀u v:F,u≠v → ∃w:F,w≠v ∧ u≠w by decide) V U₀ D
  have H:=tri_line G N L J.symm D W Y
  omega

end Torus.Pencil.Arbor.Depth.Atrium
