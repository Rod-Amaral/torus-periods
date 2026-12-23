import TorusFiveArborBranchRayIcePeak
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ice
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


theorem Two.false (G:Two 5 z f A B C):False:=by
  obtain ⟨i,l,h,X,P⟩:=Floe.eighteen729 G.good G.color G.openTips
  have O:X=A ∨ X=B ∨ X=C:=(show ∀A B C X:F,A≠B→A≠C→B≠C→X=A∨X=B∨X=C by decide)
    _ _ _ _ G.ne G.left G.right
  rcases O with rfl|rfl|rfl
  · exact P.not_gt (G.no_peak i l h)
  · exact P.not_gt (G.swap.no_peak i l h)
  have U:=G.cell i l
  obtain ⟨L,R⟩:=Fern.board.rows U.good U.color U.openTips
  have E:=(R h).model.count X
  rw [absent_row (U.votes R).1] at E
  have W:=(R h).model.scale.room X
  unfold localf at E
  norm_num only [Nat.reducePow,Nat.reduceAdd] at W E
  omega

theorem uniform729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (Q:¬ConstantClass 6 5 f):
    ∃A:F,groupSize 3 6 f A=486:=by
  obtain ⟨D,G,_⟩:=model729 H T Q
  obtain ⟨A,B,C,O,J,Z,W,U⟩:=Thicket.select G.scale
  by_cases L:0<D.win B
  · obtain ⟨L₀,R⟩:=ready243.rows H T Q
    rw [win_model R H T G] at U L W
    exact (top H T Q R O J Z W (by change 0<∑i:F,(L₀ i).win A;omega) L).false.elim
  have E:=G.scale.mass
  rw [Braid.row _ O J Z,W] at E
  have M:D.win A=3^5:=by omega
  exact ⟨A,by rw [G.count,G.scale.one M,M];decide⟩

theorem whole729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (Q:¬ConstantClass 6 5 f):
    ∃A:F,∀i l h e o:F,groupSize 3 1 (((((f ∘ put i) ∘ put l) ∘ put h) ∘ put e) ∘ put o) A=2:=by
  obtain ⟨A,V⟩:=uniform729 H T Q
  have P:OpenTips 5 f:=Q
  exact ⟨A,fun i l h e o=>((((P.down i).down l).down h).down e).level
    ((((P.down i).down l).down h).level (((P.down i).down l).level
      ((P.down i).level (P.level V i) l) h) e) o⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
