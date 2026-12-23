import TorusFiveArborBranchRayRimeSelect
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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

theorem mixed (Q:OpenTips (m+1) f):Orchard.Mixed (m+1) f:=by
  intro i A S
  have K:=(Q.down i).bound A
  rw [full_size S,pow_succ'] at K
  have M:0<3^m:=by positivity
  omega

theorem uniform243 (H:Layer 4 2 6 z f) (Q:OpenTips 4 f) (V:groupSize 3 5 f A=162):False:=by
  have K:Layer 3 3 6 (child z 0) (f ∘ put (0:F)):=H.down (mixed Q) 0
  have P:=Q.down 0
  have L:groupSize 3 4 (f ∘ put (0:F)) A=54:=Q.level V 0
  obtain ⟨i,U,W⟩:=aligned K P L
  obtain ⟨r,R,S⟩:=Ray.visible (by decide) Q H.good H.tint 0 A
  exact finish K P L (fun _=>share (i:=0) H Q V) S R U W

theorem no_open (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (Q:¬ConstantClass 6 5 f):False:=by
  obtain ⟨A,V⟩:=uniform729 H T Q
  have P:OpenTips 5 f:=Q
  exact uniform243 ((plant H T).down (mixed P) 0) (P.down 0) (A:=A) (P.level V 0)

theorem solid729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f):ConstantClass 6 5 f:=
  of_not_not (no_open H T)

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
