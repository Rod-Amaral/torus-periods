import TorusFiveArborPassagePinch
import TorusFiveArborBranchRayForayCounts
namespace Torus.Pencil.Arbor.Depth.Passage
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

open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
set_option maxHeartbeats 2100000
open Torus.Pencil.Arbor.Depth.BranchRay.Foray

theorem combined (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (Q:Tint 3 (m+1) d (child z i) g) (X:x<3^m)
    (C:f (put i (put l x))=A) (D:g (put l x)=B) (R:r≠0):
    rays (matrix f (m+1)) i A r + 3*(rays (matrix g m) l B r+
      3*Flow.toll 3 m (child (child z i) l) x d r)≤3^(m+1):=by
  have K:=(Nat.add_le_add_right (Pure.cross_two T (put_lt l X) C r) _).trans
    (Flow.cap H (put_lt l X) R i d)
  have L:=Pure.cross_two Q X D r
  have W:=gap_branch (Lip.sub H.lip i) l m d x r
  unfold Flow.toll at K ⊢
  rw [load_step (Lip.sub H.lip i)] at K
  unfold Matrix.rays matrix
  omega

theorem tight {b c u v x y:ℕ}
    (P:b≤81) (Q:c≤81)
    (T:x+y=54) (E:0<b→x=27) (G:0<c→y=27)
    (L:b+3*(x+3*u)≤243) (K:c+3*(y+3*v)≤243)
    (B:324≤b+c+9*(u+v)):
    u+v=36 ∨ (5≤u ∧ u≤18 ∧ 5≤v ∧ v≤18):=by omega

end Torus.Pencil.Arbor.Depth.Passage
