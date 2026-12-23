import TorusFiveArborBranchRayFrostlineCharge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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

theorem Focus.pair (G:Focus z f i h o A) (K:5≤matrix (f ∘ put i) 2 h A)
    (U:11≤matrix f 3 i A) (R:r≠0):
    Limits (matrix f 3 i A) (matrix (f ∘ put i) 2 h A) (matrix f 3 (i+1) (A+r))
      (matrix f 3 (i-1) (A-r)):=by
  exact pooled G.layer G.mixed G.agree K U (by simp) (Ne.symm (by simp))
    ((show ∀i:F,i+1≠i-1 by decide) i) R (by ring) (by ring)

theorem volume (f:ℕ→F) (i A:F) (R:r≠0):
    Matrix.rays (matrix f 3) i A r+Matrix.rays (matrix f 3) i A (-r)+exterior f i A=54:=by
  have E₁:=Peak.three_labels (f ∘ put (i+1)) 3 A R
  have E₂:=Peak.three_labels (f ∘ put (i-1)) 3 A R
  unfold Matrix.rays exterior matrix
  rw [←sub_eq_add_neg,sub_neg_eq_add]
  omega

theorem Focus.lower (G:Focus z f i h o A) (K:5≤matrix (f ∘ put i) 2 h A)
    (U:11≤matrix f 3 i A):
    6≤exterior f i A ∧ (12≤matrix f 3 i A → 6≤matrix (f ∘ put i) 2 h A → 18≤exterior f i A):=by
  have E:=volume f i A one_ne_zero
  have V:=G.pair K U (r:=1) one_ne_zero
  have W:=G.pair K U (r:=-1) (neg_ne_zero.mpr one_ne_zero)
  unfold Limits at V W
  unfold Matrix.rays at E
  omega

theorem Focus.upper (G:Focus z f i h o A) (K:5≤matrix (f ∘ put i) 2 h A)
    (U:11≤matrix f 3 i A) (X:exterior f i A≤9) (R:r≠0):
    8≤matrix f 3 (i+1) (A+r) ∧ matrix f 3 (i+1) (A+r)≤13 ∧
    8≤matrix f 3 (i-1) (A-r) ∧ matrix f 3 (i-1) (A-r)≤13:=by
  have E:=volume f i A R
  have V:=G.pair K U R
  have W:=G.pair K U (neg_ne_zero.mpr R)
  unfold Limits at V W
  unfold Matrix.rays at E
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
