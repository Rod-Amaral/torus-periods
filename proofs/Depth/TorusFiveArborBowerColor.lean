import TorusFiveArborShuttleBinary
namespace Torus.Pencil.Arbor.Depth.Bower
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
open Torus.Pencil.Arbor.Depth.Pillar
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}
open Torus.Pencil.Arbor.Depth.Shuttle
open Torus.Pencil.Arbor.Depth.BranchRay.Fern

theorem missing_pair (Q:matrix f m l C₀=0):∃A B:F,A≠B ∧ Binary m (f ∘ put l) A B:=by
  refine ⟨C₀+1,C₀-1,(show ∀u:F,u+1≠u-1 by decide) C₀,?_⟩
  intro x X
  have K:f (put l x)≠C₀:=by
    intro W
    have H:0<matrix f m l C₀:=of_decide_eq_true (at_point X W)
    omega
  exact (show ∀x y:F,x≠y → x=y+1 ∨ x=y-1 by decide) _ _ K

theorem no_constant (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (Q:∀l:F,∃A:F,matrix (f ∘ put i) 4 l A=0):OpenTips 4 (f ∘ put i):=by
  intro K
  obtain ⟨l,V⟩:=slice_down K
  obtain ⟨C₁,P⟩:=Q l
  obtain ⟨A,B,N,L⟩:=missing_pair P
  exact (binary81 H T L N).1 V

theorem many (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (Q:matrix (f ∘ put i) 4 l C₀=0) (X:0<matrix (f ∘ put i) 4 l A):
    28≤matrix (f ∘ put i) 4 l A:=by
  obtain ⟨u,v,N,L⟩:=missing_pair Q
  unfold matrix groupSize at X
  obtain ⟨x,Y⟩:=card_pos.mp X
  obtain ⟨Y,V⟩:=mem_filter.mp Y
  rcases L _ (mem_range.mp Y) with W|W
  · rw [show A=u from V.symm.trans W]
    exact (binary81 H T L N).2.1
  rw [show A=v from V.symm.trans W]
  exact (binary81 H T L.swap N.symm).2.1

end Torus.Pencil.Arbor.Depth.Bower
