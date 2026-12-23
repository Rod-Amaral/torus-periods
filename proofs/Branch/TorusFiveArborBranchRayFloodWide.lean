import TorusFiveArborBranchRayFloodInflate
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flood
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
open Torus.Pencil.Arbor.Depth.Landing (Cover Both affine rep)

open Torus.Pencil.Arbor.Depth.Jetty
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal

theorem given (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f)
    (Q:busy (matrix f 3) i A) (S:Solid 3 2 ((f ∘ put i) ∘ put l) A)
    (V:¬Solid 3 3 (f ∘ put i) A):Prefix 3 2 3 (child (child z i) l):=by
  have B:=double_view H T Q
  have G:Port n (child z i) (f ∘ put i) A (A+1):=
    ⟨(H.raise_height (Nat.le_add_right n 4)).restrict i,T.down H.lip i,by simp,
      1,one_ne_zero,B.shield _ one_ne_zero⟩
  exact exclude G B S V

theorem first (H:Feasible 3 4 n z) (T:Tint 3 4 2 z f)
    (Q:busy (matrix f 3) i A) (S:Solid 3 2 ((f ∘ put i) ∘ put l) A)
    (V:¬Solid 3 3 (f ∘ put i) A):Prefix 3 2 2 (child (child z i) l):=by
  have D:=inflate H
  have P:=given D (lift_tint T) Q S V
  intro x X y Y
  have E:=(dy D.lip i (put l y) (put l x))
  rw [dy (Lip.sub D.lip i),lift,lift,←mul_sub,dy H.lip,dy (Lip.sub H.lip i)] at E
  have :=P x X y Y
  norm_num at E this ⊢
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Flood
