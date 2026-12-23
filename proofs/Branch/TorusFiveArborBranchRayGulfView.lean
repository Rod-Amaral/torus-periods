import TorusFiveArborBranchRayGulfMass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate

theorem proj (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (R:r≠0) (X:0<Matrix.rays (matrix f m) i A r):
    Ray m d (child z i) (f ∘ put i) A r:=by
  rw [Matrix.rays] at X
  rcases Nat.add_pos_iff_pos_or_pos.mp X with X|X
  · obtain ⟨y,Y,D⟩:=Wave.present_iff.mpr X
    apply projected H T (by simp:i+1≠i) Y R
    change f (put (i+1) y)=A+r at D
    rw [D]
    ring
  obtain ⟨y,Y,D⟩:=Wave.present_iff.mpr X
  apply projected H T (by simp:i-1≠i) Y R
  change f (put (i-1) y)=A-r at D
  rw [D]
  ring

theorem stripe_bins (m:ℕ) (f g:ℕ→F) (A:F):stripe m f g A=Orchard.bins m f g A:=by
  funext i B
  unfold stripe Fern.band pocket Orchard.bins
  rw [filter_image,card_image_of_injective _ (put_injective i),filter_filter]
theorem Basin5.total (G:Basin5 z f i o A) (R:r≠0):
    69≤Matrix.rays (matrix f 4) i A r+Matrix.rays (matrix f 4) i A (-r):=by
  have :=G.sum
  rcases (show ∀u:F,u ≠ 0 → u = 1 ∨ u = -1 by decide) r R with rfl|rfl
  · assumption
  rwa [neg_neg,add_comm]

theorem Basin5.visible (G:Basin5 z f i o A) (R:r≠0):
    Ray 4 3 (child z i) (f ∘ put i) A r:=by
  refine Gulf.proj (i:=i) (A:=A) G.grid.good G.grid.tint R ?_
  have L:=far G.grid (by decide) G.core (neg_ne_zero.mpr R)
  have :=G.total R
  norm_num only [Nat.reduceAdd,Nat.reducePow] at L
  omega

def array (z:ℕ→ℤ) (f:ℕ→F) (A:F):=stripe 3 f (tint 3 3 z) A

theorem Basin5.bound (G:Basin5 z f i o A) (R:r≠0) (l B:F):
    across (array (child z i) (f ∘ put i) A) l B r≤27:=by
  have V:=(G.visible R).screen (agree_digit (G.grid.down i).tint A)
  rw [across,array,stripe_bins]
  exact screen_three V l B

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
