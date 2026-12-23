import TorusFiveArborPillarRows
namespace Torus.Pencil.Arbor.Depth.Pillar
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
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan

theorem rows_six (G:Node 4 z f A B) (J:Node 4 z f B A) (U:Layer 4 2 6 z f)
    (W:Orchard.Mixed 4 f) (C:F):Groups.Cap C 6 3 f:=by
  intro i l h
  have K:=rows27 G J U.budget W i
  have P:=rows9 (G.down (fun u=>W.upper u A) i) (J.down (fun u=>W.upper u B) i) K l
  exact ((U.down W i).down K l).local_six P h C

theorem strip (G:Node 4 z f A B) (J:Node 4 z f B A) (U:Layer 4 2 6 z f)
    (W:Orchard.Mixed 4 f):False:=by
  have V:=rows_six G J U W
  exact reject_bands (A:=A) (B:=B) ⟨G,by decide,V A,V B⟩ ⟨J,by decide,V B,V A⟩ U.budget

theorem access (P:busy (matrix f m) i A):Visible 3 m f i A:=by
  intro r R
  have U:=Peak.positive (M:=matrix f m) (i:=i) (A:=A) P R
  unfold Matrix.rays matrix groupSize at U
  rcases Nat.add_pos_iff_pos_or_pos.mp U with K|K
  · obtain ⟨x,X⟩:=card_pos.mp K
    obtain ⟨X,C⟩:=mem_filter.mp X
    exact ⟨i+1,by simp,x,mem_range.mp X,by simp only [Function.comp_apply] at C;rw [C];ring⟩
  obtain ⟨x,X⟩:=card_pos.mp K
  obtain ⟨X,C⟩:=mem_filter.mp X
  exact ⟨i-1,by simp,x,mem_range.mp X,by simp only [Function.comp_apply] at C;rw [C];ring⟩

theorem neighbor (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 5 (f ∘ put i) A B) (N:A≠B) (P:busy (matrix f 5) i A):
    Node 4 (child z i) (f ∘ put i) A B:=by
  refine ⟨H.restrict i,T.down H.lip i,V,N,?_,(Shelter.root 5 5 z f A).shield.down H T (access P)⟩
  intro d K W r R x X C
  rw [show d=5 by omega]
  have J:=Peak.limit H T R (i:=i) (A:=A) X C
  have E:=Peak.positive (M:=matrix f 5) (i:=i) (A:=A) P R
  norm_num only [Nat.reducePow] at J ⊢
  omega

theorem no_pair (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 5 (f ∘ put i) A B) (N:A≠B) (P:busy (matrix f 5) i A)
    (U:busy (matrix f 5) i B):False:=by
  have W (i:F):Orchard.Mixed 4 (f ∘ put i):=fun _ _ S=>no81 H T S
  exact strip (neighbor H T V N P) (neighbor H T V.swap N.symm U)
    ((plant H T).down (grown W) i) (W i)

end Torus.Pencil.Arbor.Depth.Pillar
