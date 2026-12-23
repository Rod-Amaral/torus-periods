import TorusFiveArborAtriumCounts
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

-- Adapted from TorusFiveArborBranchRayMatrixPrice for a row with two exterior colors.
theorem Pane.second_bill (G:Pane z f A B i l x) (Q:num z i h U₀=6):
    ∃w<3^2,BranchRay.Matrix.lowerg z i h w=U₀ ∧ 7≤need 2 2 5 (BranchRay.Matrix.base z i h) w:=by
  have H:=G.good.restrict h
  obtain ⟨w,W,C,P⟩:=first_bill (H.restrict 0).lip (G.fourth Q 0) (G.two Q 0)
  have D:=price_step H.lip (G.six Q) (i:=0) W C 2
  rw [G.two Q] at D
  change groupSize 3 2 (BranchRay.Matrix.lowerg z i h) U₀=6 at Q
  refine ⟨_,put_lt 0 W,C,?_⟩
  unfold BranchRay.Matrix.base
  norm_num at D
  omega

theorem Pane.volume (_G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    groupSize 3 3 (BranchRay.Matrix.next z i) U₀=18:=by
  rw [matrix_sum,sumcol]
  change num z i 0 U₀+num z i 1 U₀+num z i 2 U₀=18
  rw [Q,Q,Q]

theorem Pane.third_bill (G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    ∃w<3^3,BranchRay.Matrix.next z i w=U₀ ∧ 33≤need 3 2 5 (child z i) w:=by
  obtain ⟨w,W,C,P⟩:=G.second_bill (Q 0)
  have Z:=G.whole (U₀:=U₀) (fun h=>by rw [Q];decide)
  have D:=price_step G.good.lip Z (i:=0) W C 2
  rw [G.volume Q] at D
  have K:groupSize 3 2 (BranchRay.Matrix.next z i ∘ put (0:F)) U₀=6:=Q 0
  refine ⟨_,put_lt 0 W,C,?_⟩
  unfold BranchRay.Matrix.base at P
  norm_num only [Nat.reduceAdd] at D
  omega


-- Adapted from TorusFiveArborBranchRayMatrixToll for a row with two exterior colors.
theorem Pane.another (G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    ∃y<3^2,BranchRay.Matrix.next z i (put (0:F) y)≠U₀:=by
  by_contra! L
  have H:Solid 3 2 (BranchRay.Matrix.next z i ∘ put (0:F)) U₀:=L
  have K:=G.volume Q
  have E:num z i 0 U₀=9:=full_size H
  have :=Q 0
  omega

end Torus.Pencil.Arbor.Depth.Atrium
