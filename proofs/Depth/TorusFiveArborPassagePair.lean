import TorusFiveArborPassageOutside
namespace Torus.Pencil.Arbor.Depth.Passage
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f g : ℕ → ZMod p}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Jetty
local notation "F" => ZMod 3
variable {M:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Duet
variable {c e₀ h₀:F}

variable {f g:ℕ→F} {i A l:F}

theorem varies (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (I:l≠i) (S:Solid 3 5 (f ∘ put l) A):Vary z f i A:=by
  intro v
  by_contra! L
  have P:Prefix 3 5 5 (child z l):=by
    intro x X y Y
    have K:=dvd_sub (L l I y Y (S _ Y)) (L l I x X (S _ X))
    rw [sub_sub_sub_cancel_right,dy H.lip,show 6=5+1 by rfl,pow_succ'] at K
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp K
  have Q:Tint 3 5 4 (child z l) (fun _=>0):=by
    intro x X y Y
    simp only [sub_self,mul_zero]
    exact Int.modEq_zero_iff_dvd.mpr (P x X y Y)
  exact fresh H (prefix_tint T) Q 0 0 fun _ _=>rfl

theorem pair (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (I:l≠i) (S:Solid 3 5 (f ∘ put i) A) (U:Solid 3 5 (f ∘ put l) A)
    (Q:Tint 3 5 4 (child z i) g) (h:F):
    Layer 3 3 6 (child (child z i) h) (g ∘ put h):=
  site H T S Q (varies H T I U) h

end Torus.Pencil.Arbor.Depth.Passage
