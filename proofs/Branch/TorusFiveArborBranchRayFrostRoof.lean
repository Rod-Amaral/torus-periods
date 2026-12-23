import TorusFiveArborBranchRayFrostCost
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


theorem Grove.roof_step (G:Grove 3 z f A B C) (V:Roof M f A) (L:39≤M):
    Roof (13+2*M/3) f A:=by
  intro i l
  let g:=localf f i l
  have E:39≤13+2*M/3:=by omega
  change groupSize 3 4 g A≤13+2*M/3
  obtain ⟨h,K,U⟩:=highest g A 3
  norm_num only [Nat.reduceAdd] at U
  by_cases J:14≤matrix g 3 h A
  · have W:=G.path.down i
    have X:=W.down l
    obtain ⟨v,o,I,J₁,J₂,T,Y⟩:=X.cost (h:=h) J K (G.across V i l) (G.no_align (h:=h) J)
    change matrix g 3 v A≤13 at T
    change 3*(matrix g 3 h A+matrix g 3 o A)≤2*M at Y
    rw [sizes,Braid.row _ I J₁ J₂]
    unfold matrix at *
    omega
  omega

theorem Grove.roof (G:Grove 3 z f A B C):Roof 39 f A:=by
  have K:Roof 45 f A:=fun i l=>((G.down i).down l).range.2
  have K₁:Roof 43 f A:=G.roof_step K (by decide)
  have K₂:Roof 41 f A:=G.roof_step K₁ (by decide)
  have K₃:Roof 40 f A:=G.roof_step K₂ (by decide)
  exact G.roof_step K₃ (by decide)

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
