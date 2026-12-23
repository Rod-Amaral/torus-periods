import TorusFiveArborBranchRayForayOutside
namespace Torus.Pencil.Arbor.Depth.BranchRay.Foray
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
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge

theorem balance (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0)
    (E:Tint 3 (a+1) d (child z i) g)
    (X:0<Matrix.rays (matrix f (a+1)) i A r)
    (Y:0<Matrix.rays (matrix f (a+1)) i A (-r))
    (l B:F):3*matrix g a l B=groupSize 3 (a+1) g B:=by
  have D:=line_eq H T S R X E l B
  have M:=line_eq H T S (neg_ne_zero.mpr R) Y E l B
  rw [Matrix.rays] at D
  rw [Matrix.rays,←sub_eq_add_neg,sub_neg_eq_add] at M
  have P:=Peak.three_labels (g ∘ put (l+1)) a B R
  have Q:=Peak.three_labels (g ∘ put (l-1)) a B R
  rw [row_sum (i:=l) a g B zero_ne_one]
  unfold matrix at *
  omega

theorem charges (f:ℕ→F) (A:F) (m:ℕ) (I:i≠l) (J:i≠h) (K:l≠h):
    Matrix.rays (matrix f m) i A 1+Matrix.rays (matrix f m) i A (-1)+
      (matrix f m l A+matrix f m h A)=2*3^m:=by
  have P:=Peak.three_labels (f ∘ put (i+1)) m A one_ne_zero
  have Q:=Peak.three_labels (f ∘ put (i-1)) m A one_ne_zero
  have U:=row_sum (i:=i) m f A zero_ne_one
  have V:=sum_total f m A I J K
  rw [Matrix.rays,Matrix.rays,←sub_eq_add_neg,sub_neg_eq_add]
  unfold matrix at *
  omega

theorem minimum (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A)
    (I:i≠l) (J:i≠h) (K:l≠h)
    (E:Tint 3 (a+1) d (child z i) g)
    (U:2*(matrix f (a+1) l A+matrix f (a+1) h A)<3*3^(a+1))
    (Z:0<groupSize 3 (a+1) g B):
    2*3^(a+1)≤2*groupSize 3 (a+1) g B+(matrix f (a+1) l A+matrix f (a+1) h A):=by
  have V:=charges f A (a+1) I J K
  have D:=G.threshold L S one_ne_zero
  have N:=G.threshold L S (by decide:(-1:F)≠0)
  have X:0<Matrix.rays (matrix f (a+1)) i A 1:=by omega
  have Y:0<Matrix.rays (matrix f (a+1)) i A (-1):=by omega
  have W:=balance G.good G.tint S one_ne_zero E X Y 0 B
  have T₁:=cell_cost G.good G.tint S one_ne_zero X E (l:=0) (B:=B) (by omega)
  have T₂:=cell_cost G.good G.tint S (by decide:(-1:F)≠0) Y E (l:=0) (B:=B) (by omega)
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Foray
