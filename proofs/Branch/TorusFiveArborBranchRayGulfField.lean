import TorusFiveArborBranchRayGulfView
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

theorem Basin5.drive (G:Basin5 z f i o A) (R:r≠0)
    (Q:0<array (child z i) (f ∘ put i) A l B):
    Matrix.rays (matrix f 4) i A r+
      3*Matrix.rays (array (child z i) (f ∘ put i) A) l B r≤81:=by
  obtain ⟨x,X,C,D⟩:=stripe_point Q
  have P:=stripe_load (G.grid.down i).tint X C D r
  have E:=Peak.limit G.grid.good G.grid.tint R (i:=i) (A:=A) (put_lt l X) C
  norm_num only [Nat.reduceAdd,Nat.reducePow] at E P
  unfold array
  omega

theorem Basin5.board (G:Basin5 z f i o A):
    ∃r:F,Board (array (child z i) (f ∘ put i) A) (matrix f 4 i A) r:=by
  obtain ⟨r,R,K⟩:∃r:F,r≠0 ∧ 35≤Matrix.rays (matrix f 4) i A r:=by
    by_cases D:35≤Matrix.rays (matrix f 4) i A 1
    · exact ⟨1,one_ne_zero,D⟩
    have :=G.sum
    exact ⟨-1,by decide,by omega⟩
  have U (j:F):width (array (child z i) (f ∘ put i) A) j=matrix (f ∘ put i) 3 j A:=
    stripe_sum _ _ _ _ _
  refine ⟨r,R,G.card,?_,?_,G.bound (neg_ne_zero.mpr R),?_,?_⟩
  · rw [U,U,U]
    exact (matrix_sum (f ∘ put i) 3 A).symm
  · intro j
    rw [U]
    exact G.bands j
  · intro l B Q
    have :=G.drive R Q
    omega
  intro l B Q
  have :=G.drive R Q
  have :=G.drive (neg_ne_zero.mpr R) Q
  have :=G.total R
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
