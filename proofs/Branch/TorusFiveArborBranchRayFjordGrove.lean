import TorusFiveArborBranchRayFjordPoll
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

theorem gain81 (G:Atlas z f A B C) (i l:F)
    (M:Quorum.Model 2 (localf f i l) D₀) (X:D₀.win C=0) (W:3^2<2*D₀.win A)
    (P:Wind 2 5 (localz z i l) (localf f i l) A):
    Gain 4 5 (localz z i l) (localf f i l) A:=by
  have U:=(G.grid.down i).down l
  choose L E using fun j:F=>(U.down j).pairs
  have R:Fern.Rows 1 (localz z i l) (localf f i l) L:=E
  have H:=U.beam (d:=2) (by decide)
  have T:=U.low
  have K:=Firth.limits R H T
  have Y (A:F):D₀.win A=(merge L).win A:=
    win_unique M (Quorum.Model.join (fun j=>(R j).model) K.rules) A
  rw [Y] at X W
  have D:=(Fjord.base ((tight G).down i |>.down l) R H T G.ne G.left G.right X
    (by norm_num at W;omega)).1
  rcases D with D|D
  · exact scaled_join (k:=1) P U.good.lip U.tint (fun h=>(D.down h).dense)
      (gain27 G i l) (by decide)
  obtain ⟨h,Q⟩:=D.2.2
  exact (G.noPeak i l ⟨h,Q⟩).elim

theorem gain243 (G:Atlas z f A B C) (i:F)
    (M:Quorum.Model 3 (f ∘ put i) D₀) (X:D₀.win C=0) (W:3^3<2*D₀.win A)
    (P:Wind 3 5 (child z i) (f ∘ put i) A):
    Gain 5 5 (child z i) (f ∘ put i) A:=by
  have U:=G.grid.down i
  choose L E using fun l:F=>(U.down l).board
  have R:Fern.Rows 2 (child z i) (f ∘ put i) L:=E
  have H:=U.beam (d:=3) (by decide)
  have T:=U.low
  have D:=Fjord.share ((tight G).down i) R H T M G.ne G.left G.right X W
  apply scaled_join (k:=1) P U.good.lip U.tint
    (fun l=>⟨_,(D l).2,(R l).model.win A⟩) _ (by decide)
  intro l
  apply gain81 G i l (R l).model (D l).1 (D l).2
  apply carry P H T G.ne _ l
  intro o
  have V:12≤matrix (f ∘ put i) 3 o B:=G.swap.lower i o
  norm_num;omega

theorem gain729 (G:Atlas z f A B C)
    (M:Quorum.Model 4 f D₀) (X:D₀.win C=0) (W:3^4<2*D₀.win A):
    Gain 6 5 z f A:=by
  obtain ⟨L,R,_⟩:=G.grid.rows
  have H:=G.grid.beam (d:=4) (by decide)
  have T:=G.grid.low
  have D:=Fjord.share (tight G) R H T M G.ne G.left G.right X W
  have P:=Wind.root G.fit
  apply scaled_join (k:=1) P G.grid.good.lip G.grid.tint
    (fun i=>⟨_,(D i).2,(R i).model.win A⟩) _ (by decide)
  intro i
  apply gain243 G i (R i).model (D i).1 (D i).2
  apply carry P H T G.ne _ i
  intro o
  have V:=G.swap.lower o 0;have :=G.swap.lower o 1;have :=G.swap.lower o 2
  unfold matrix
  rw [sizes,sum3]
  unfold localf at *
  norm_num;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fjord
