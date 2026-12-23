import TorusFiveArborLandingCap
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

theorem adjacent (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f) (R:r≠0)
    (Q:Matrix.rays (matrix f 3) i A r=0):
    matrix f 3 i A≤matrix f 3 (i+1) A ∧ matrix f 3 i A≤matrix f 3 (i-1) A ∧
    0<matrix f 3 (i+1) (A-r) ∧ 0<matrix f 3 (i-1) (A+r):=by
  unfold Matrix.rays at Q
  have E:=exc W (i+1) A R
  have F₁:=exc W (i-1) A R
  have X:0<matrix f 3 (i+1) (A-r):=by omega
  have Y:0<matrix f 3 (i-1) (A+r):=by omega
  have Z:=Matrix.rays_bound G.good G.tint X (neg_ne_zero.mpr R)
  have Z':=Matrix.rays_bound G.good G.tint Y (neg_ne_zero.mpr R)
  rw [Matrix.rays,(show ∀i:F,i+1+1=i-1 by decide) i,
    (show ∀a r:F,a-r+ -r=a+r by decide) A r,add_sub_cancel_right,
    sub_neg_eq_add,sub_add_cancel] at Z
  rw [Matrix.rays,sub_add_cancel,←sub_eq_add_neg,add_sub_cancel_right,
    (show ∀i:F,i-1-1=i+1 by decide) i,
    (show ∀a r:F,a+r- -r=a-r by decide) A r] at Z'
  have P:=whole f (i+1) A R
  have L:=whole f (i-1) A R
  norm_num only [Nat.reducePow] at Z Z'
  exact ⟨by omega,by omega,X,Y⟩

end Torus.Pencil.Arbor.Depth.Landing
