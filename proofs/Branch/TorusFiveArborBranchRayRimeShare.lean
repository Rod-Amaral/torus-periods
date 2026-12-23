import TorusFiveArborBranchRayRimeTwenty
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

theorem both_cap (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f) (R:r≠0)
    (X:x<3^m) (C:f (put i x)=A):
    3*(Flow.toll 3 m (child z i) x d r+Flow.toll 3 m (child z i) x d (-r))≤
      matrix f m (i+1) A+matrix f m (i-1) A:=by
  have K:=(Nat.add_le_add_right (Pure.cross_two T X C r) _).trans (Flow.cap H X R i d)
  have L:=(Nat.add_le_add_right (Pure.cross_two T X C (-r)) _).trans (Flow.cap H X (neg_ne_zero.mpr R) i d)
  have E₁:=Peak.three_labels (f ∘ put (i+1)) m A R
  have E₂:=Peak.three_labels (f ∘ put (i-1)) m A R
  unfold Matrix.rays matrix at *
  rw [←sub_eq_add_neg,sub_neg_eq_add] at L
  omega

theorem share (H:Layer 4 2 6 z f) (Q:OpenTips 4 f) (V:groupSize 3 5 f A=162)
    (X:x<3^4) (C:f (put i x)=A) (K:135≤need 4 3 4 (child z i) x):
    Flow.toll 3 4 (child z i) x 4 1+Flow.toll 3 4 (child z i) x 4 2=36:=by
  have U:=both_cap H.good H.tint one_ne_zero X C
  rw [Q.level V (i+1),Q.level V (i-1),show -(1:F)=2 by decide] at U
  have M:=Groups.price_step H.good.lip (agree_digit H.tint A) (i:=i) X C 2
  have E:groupSize 3 4 (f ∘ put i) A=54:=Q.level V i
  have B:=H.budget.three (put_lt i X)
  rw [flow_parts] at K
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at U M B K
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
