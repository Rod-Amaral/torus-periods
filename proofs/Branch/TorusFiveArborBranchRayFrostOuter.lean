import TorusFiveArborBranchRayFrostAligned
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


def Across (M:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀d:ℕ,3<d→d<6→∀r:F,r≠0→∀x<3^4,f x=A→∀y<3^4,f y=A→
    3*(load 4 d r z x+load 4 d (-r) z y)≤2*M

theorem two_limit (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f) (R:r≠0)
    (X:x<3^m) (C:f (put i x)=A) (Y:y<3^m) (D:f (put i y)=A):
    3*(load m d r (child z i) x+load m d (-r) (child z i) y)≤
      matrix f m (i+1) A+matrix f m (i-1) A:=by
  have K:=Peak.limit H T R X C
  have L:=Peak.limit H T (neg_ne_zero.mpr R) Y D
  have E₁:=Peak.three_labels (f ∘ put (i+1)) m A R
  have E₂:=Peak.three_labels (f ∘ put (i-1)) m A R
  unfold Matrix.rays matrix at *
  rw [←sub_eq_add_neg,sub_neg_eq_add] at L
  omega

def Roof (M:ℕ) (f:ℕ→F) (A:F):Prop:=∀i l:F,weight 4 f A i l≤M

theorem Roof.outer (V:Roof M f A) (i:F):groupSize 3 5 (f ∘ put i) A≤3*M:=by
  rw [sizes,sum3]
  have :=V i 0;have :=V i 1;have :=V i 2
  unfold weight at *
  omega

theorem Grove.across (G:Grove 3 z f A B C) (V:Roof M f A) (i l:F):
    Across M (localz z i l) (localf f i l) A:=by
  intro d K U r R x X E y Y D
  have H:Feasible 3 6 14 z:=G.good
  have T:Tint 3 6 5 z f:=G.color
  unfold localz
  rcases (show d=4 ∨ d=5 by omega) with rfl|rfl
  · have L:=two_limit (H.restrict i) (T.down H.lip i) R (i:=l) X E Y D
    exact L.trans (by
      have :=V i (l+1);have :=V i (l-1)
      unfold weight matrix at *
      omega)
  have L:=two_limit H T R (i:=i) (put_lt l X) E (put_lt l Y) D
  rw [load_step (Lip.sub H.lip i),load_step (Lip.sub H.lip i)] at L
  have :=V.outer (i+1);have :=V.outer (i-1)
  unfold matrix at *
  norm_num only [Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
