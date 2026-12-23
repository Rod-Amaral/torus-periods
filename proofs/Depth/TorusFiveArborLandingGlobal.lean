import TorusFiveArborLandingAdjacent
namespace Torus.Pencil.Arbor.Depth.Landing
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Jetty
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal

theorem reaches (M:F→F→ℕ) (R:r≠0)
    (Q:0<Matrix.rays M i A r) (V:0<Matrix.rays M i A (-r)):
    busy M i A:=by
  have K (a:F) (P:a≠0):0<Matrix.rays M i A a:=by
    rcases (show ∀a r:F,a≠0 → r≠0 → a=r ∨ a= -r by decide) a r P R with rfl|rfl <;> assumption
  exact ⟨K 1 (by decide),K 2 (by decide)⟩

theorem absent18 (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f) (R:r≠0)
    (Q:Matrix.rays (matrix f 3) i A r=0):matrix f 3 i A≤18:=by
  obtain ⟨D,E,X,Y⟩:=adjacent G W R Q
  rcases exc W i A R with P|P
  · apply D.trans
    apply limit18 G W
    apply reaches _ R
    · rw [Matrix.rays,(show ∀i:F,i+1+1=i-1 by decide) i]
      omega
    rw [Matrix.rays,add_sub_cancel_right,sub_neg_eq_add]
    omega
  apply E.trans
  apply limit18 G W
  apply reaches _ R
  · rw [Matrix.rays,(show ∀i:F,i-1-1=i+1 by decide) i]
    omega
  rw [Matrix.rays,sub_add_cancel,←sub_eq_add_neg]
  omega

theorem all18 (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f) (i A:F):matrix f 3 i A≤18:=by
  by_contra! L
  have P (r:F) (R:r≠0):0<Matrix.rays (matrix f 3) i A r:=
    Nat.pos_of_ne_zero (fun Z=>L.not_ge (absent18 G W R Z))
  exact L.not_ge (limit18 G W ⟨P 1 (by decide),P 2 (by decide)⟩)

end Torus.Pencil.Arbor.Depth.Landing
