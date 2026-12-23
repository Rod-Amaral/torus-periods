import TorusFiveArborBranchRayIceRoot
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


theorem price_uniform (H:Feasible 3 (a+1) n z)
    (Q:OpenTips a f) (T:Tint 3 (a+1) a z f) (M:Veil a 6 z f A) (V:Fit a 6 z f A)
    (X:groupSize 3 (a+1) f A=2*3^a) (J:a<6):
    Spire.Pressure (a+1) 6 (Torus.PrimeBudget.cost 3 (a+1) (2*3^a-1)) z f A:=by
  have K:=M.full Q H T J X V
  obtain ⟨x,W,C,E⟩:=Canopy.pressure H.lip K (by rw [X];positivity) 1
  rw [X] at E
  exact ⟨K.share,x,W,C,E.trans (Nat.le_add_right _ _)⟩

theorem Two.no54 (G:Two 4 z f A B C) (Y:Layer 4 2 6 z f)
    (R:Fern.Rows 3 z f L) (X:(L h).win A=3^3):False:=by
  have U:=R.uniform X
  have P:=measure R G.good G.color G.ne G.left G.right (G.votes R).1 U
  have D:=price_uniform (G.good.restrict h) (G.openTips.down h) (G.color.down G.good.lip h)
    (G.veil.down G.openTips G.good G.color h) (subfit G.good.lip G.fit h) U (by decide)
  rw [show Torus.PrimeBudget.cost 3 (3+1) (2*3^3-1)=135 by decide] at D
  have K₁:=Spire.climb (K₀:=459) Y D U (by decide:0<2*3^3)
    (fun _=>Nat.zero_le _) (by decide) (.inl (by decide)) (by decide)
    (by norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at P ⊢;omega)
  obtain ⟨x,X₁,E,W⟩:=K₁.high
  have K:=Y.budget.three X₁
  have N:=Spire.tail_charge (b:=2) (d:=5) (d₁:=1) (D:=6) (by decide) (by decide) 5 x z
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at K W
  omega

theorem Two.inner (G:Two 4 z f A B C) (Y:Layer 4 2 6 z f) (l:F):
    Two 3 (child z l) (f ∘ put l) A B C:=by
  obtain ⟨L,R⟩:=Fern.island.rows G.good G.color G.openTips
  have K:=(R.limits G.good G.color).parts G.ne G.left G.right (G.votes R).1 l
  have U:(L l).win A≠3^3:=G.no54 Y R
  have V:(L l).win B≠3^3:=G.swap.no54 Y R
  exact G.descend R (by omega) (by omega)

theorem Two.layer (G:Two 5 z f A B C) (i:F):
    Layer 4 2 6 (child z i) (f ∘ put i):=
  (plant G.good G.color).down G.mixed i

theorem Two.cell (G:Two 5 z f A B C) (i l:F):
    Two 3 (localz z i l) (localf f i l) A B C:=(G.row i).inner (G.layer i) l

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
