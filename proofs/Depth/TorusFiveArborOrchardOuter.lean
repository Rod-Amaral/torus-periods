import TorusFiveArborOrchardPair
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

theorem total_sum (v:F→ℕ):total v=∑r:F,v r:=(sum3 v).symm

theorem rotate_sum (v:F→ℕ) (u:F):v u+v (u+1)+v (u-1)=total v:=by
  rw [total_sum]
  exact (Braid.row v (by simp) ((show ∀u:F,u≠u-1 by decide) u) ((show ∀u:F,u+1≠u-1 by decide) u)).symm

theorem Seven.external (G:Seven z f A i l):
    ∃E:F→ℕ,Orchard.total E=6 ∧ ∀x<3^2,f (put i x)=A →
      ∀r:F,E r+3*load 2 7 r (child z i) x≤9:=by
  obtain ⟨P,Q⟩:=G.ready7
  have K:0<groupSize 3 2 (f ∘ put i) A:=by rw [G.size];decide
  obtain ⟨x,X⟩:=card_pos.mp K
  obtain ⟨X,C⟩:=mem_filter.mp X
  have X₁:=mem_range.mp X
  let B:=tint 3 7 z (put i x)
  let N:=bins 2 f (tint 3 7 z) A
  refine ⟨Matrix.rays N i B,?_,?_⟩
  · have H:=G.total
    rw [row_sum (i:=i) 2 f A zero_ne_one,G.size] at H
    rw [total_sum]
    simp only [Matrix.rays,sum_add_distrib]
    have T₁:∑r:F,N (i+1) (B+r)=groupSize 3 2 (f ∘ put (i+1)) A:=
      (Equiv.sum_comp (Equiv.addLeft B) (N (i+1))).trans (bin_total _ _ _ _ _)
    have T₂:∑r:F,N (i-1) (B-r)=groupSize 3 2 (f ∘ put (i-1)) A:=
      (Equiv.sum_comp (Equiv.subLeft B) (N (i-1))).trans (bin_total _ _ _ _ _)
    rw [T₁,T₂]
    omega
  intro y Y D r
  have V:=seal_row P Q G.tree.good.lip X₁ C Y D
  have L:=top_limit (d:=7) G.tree.good.free (by decide) (put_lt i Y) r
  rw [load_step G.tree.good.lip] at L
  exact (Nat.add_le_add_right (cross_bins P Y D V r) _).trans L

end Torus.Pencil.Arbor.Depth.Orchard
