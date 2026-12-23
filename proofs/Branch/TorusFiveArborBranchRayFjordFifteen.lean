import TorusFiveArborBranchRayFenConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fjord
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

theorem gain27 (G:Atlas z f A B C) (i l h:F):
    Gain 3 5 (child (localz z i l) h) (localf f i l ∘ put h) A:=by
  have P:=(((Fen.start G.grid).down i).down l).down h
  have W:=subfit ((G.grid.down i).down l).good.lip (G.fit81 i l) h
  exact ⟨G.plain_agree i l (G.noPeak i l) h,
    fun o=>(P.down o).leaf (subfit P.grid.good.lip W o)⟩

theorem charge27 (G:Atlas z f A B C) (i l:F) (K:matrix (localf f i l) 3 h A=15):
    ∃x<3^3,localf f i l (put h x)=A ∧ 45≤need 3 2 5 (child (localz z i l) h) x:=by
  have P:=(((Fen.start G.grid).down i).down l).down h
  obtain ⟨x,X,D,U⟩:=Reserve.bill (k:=0) (t:=2) (D:=5) (b:=2) (a:=5)
    P.grid.good (gain27 G i l h) (Canopy.blocks P.grid.good.lip P.grid.tint A) K (by decide)
  rw [show PrimeBudget.cost 3 2 (5-1)=6 by decide] at U
  exact ⟨x,X,D,by unfold localz;norm_num [Reserve.penalty] at U;omega⟩

theorem charge81 (G:Atlas z f A B C) (i l:F)
    (Q:42≤groupSize 3 4 (localf f i l) A) (K:matrix (localf f i l) 3 h A=15)
    (P:PartialPrefix 3 4 5 (localz z i l) (localf f i l) A):
    ∃x<3^4,localf f i l x=A ∧ 162≤need 4 2 5 (localz z i l) x:=by
  obtain ⟨x,X,D,U⟩:=charge27 G i l K
  have L:=Groups.price_step ((G.grid.down i).down l).good.lip P (i:=h) X D 2
  unfold matrix at K
  refine ⟨_,put_lt h X,D,?_⟩
  norm_num only [localf,localz,Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fjord
