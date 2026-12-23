import TorusFiveArborOrchardWall
namespace Torus.Pencil.Arbor.Depth.Orchard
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

theorem Edge.reject (G:Edge z f A E) (K:groupSize 3 2 f A=7)
    (Q:Solid 3 1 (f ∘ put l) A) (V:∃u:F,2≤layout z f A l u):False:=by
  have B (i:F):total (layout z f A i)=groupSize 3 1 (f ∘ put i) A:=
    (total_sum _).trans (bin_total _ _ _ _ _)
  have L (i:F):total (layout z f A i)≤3:=by
    rw [B]
    have :=away_sum 3 1 (f ∘ put i) A
    omega
  apply endpoint L
  · rw [total_sum]
    simp only [B]
    rwa [←sizes]
  · exact ⟨l,(B l).trans (full_size Q),V⟩
  · intro r
    have :=G.bound K r
    omega
  · have :=G.bound K 0
    have :=G.bound K 1
    have :=G.bound K 2
    have :=G.sum
    unfold total at *
    omega
  intro i u D
  obtain ⟨x,X,C,Y,r,W⟩:=collide G.lip G.early D
  have :=G.inner X C Y r
  have :=G.bound K (r+1)
  have :=G.bound K (r-1)
  have :=rotate_sum E r
  have :=G.sum
  exact ⟨r,by omega,by omega⟩

theorem Seven.false (G:Seven z f A i l):False:=by
  obtain ⟨E,J,W⟩:=G.external
  have Z:Edge (child z i) (f ∘ put i) A E:=⟨G.nine.good.lip,G.ready7.2,J,W⟩
  exact Z.reject G.size G.full G.pair

theorem Stand.six_bound (G:Stand 2 4 z f) (W:Mixed 2 f) (i A:F):matrix f 2 i A≤6:=by
  by_contra! L
  obtain ⟨l,V⟩:=G.seven W (i:=i) (A:=A) L
  exact V.false

end Torus.Pencil.Arbor.Depth.Orchard
