import TorusFiveArborBranchRayFerryPrice
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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

theorem Stage.limit18 (G:Stage z f) (W:Orchard.Mixed 3 f) (Q:busy (matrix f 3) i A):
    matrix f 3 i A≤18:=by
  by_contra! L
  obtain ⟨C,l,S⟩:=G.heavy L
  have P:=G.price Q S (W i A)
  have U (u:F):matrix f 3 (i+1) u<27:=by
    by_contra! Y
    exact W (i+1) u (Groups.enough Y)
  have F₁:=Landing.whole f (i+1) A one_ne_zero
  have F₂:=Landing.whole f (i-1) A one_ne_zero
  have R (r:F) (N:r≠0) (X:0<matrix f 3 (i+1) (A+r)):
      matrix f 3 i A+matrix f 3 (i-1) (A-r)≤27:=by
    have V:=Matrix.rays_bound G.good G.tint X N
    rw [Matrix.rays,(show ∀i:F,i+1+1=i-1 by decide) i,
      (show ∀a r:F,a+r+r=a-r by decide) A r,add_sub_cancel_right,
      add_sub_cancel_right] at V
    rw [add_comm]
    exact V
  have X:=R 1 one_ne_zero (by have :=U (A-1);omega)
  have Y:=R (-1) (by decide) (by rw [←sub_eq_add_neg];have :=U (A+1);omega)
  rw [sub_neg_eq_add] at Y
  omega

theorem Stage.absent18 (G:Stage z f) (W:Orchard.Mixed 3 f) (R:r≠0)
    (Q:Matrix.rays (matrix f 3) i A r=0):matrix f 3 i A≤18:=by
  obtain ⟨D,E,X,Y⟩:=G.adjacent W R Q
  rcases Landing.exc W i A R with P|P
  · apply D.trans
    apply G.limit18 W
    apply Landing.reaches _ R
    · rw [Matrix.rays,(show ∀i:F,i+1+1=i-1 by decide) i]
      omega
    rw [Matrix.rays,add_sub_cancel_right,sub_neg_eq_add]
    omega
  apply E.trans
  apply G.limit18 W
  apply Landing.reaches _ R
  · rw [Matrix.rays,(show ∀i:F,i-1-1=i+1 by decide) i]
    omega
  rw [Matrix.rays,sub_add_cancel,←sub_eq_add_neg]
  omega

theorem Stage.all18 (G:Stage z f) (W:Orchard.Mixed 3 f) (i A:F):matrix f 3 i A≤18:=by
  by_contra! L
  have P (r:F) (R:r≠0):0<Matrix.rays (matrix f 3) i A r:=
    Nat.pos_of_ne_zero (fun Z=>L.not_ge (G.absent18 W R Z))
  exact L.not_ge (G.limit18 W ⟨P 1 (by decide),P 2 (by decide)⟩)

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
