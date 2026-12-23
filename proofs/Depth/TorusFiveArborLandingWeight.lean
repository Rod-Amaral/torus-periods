import TorusFiveArborLandingAvoid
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

theorem full_slope (G:Port z f A B) (R:r≠0) (X:x<3^3)
    (Q:∀y∈U, Exact 3 1 ((y:ℤ)-x) ∧ matchAt 3 3 1 r ((y:ℤ)-x) (z y-z x))
    (W:U⊆range (3^3)):U.card≤3:=by
  let g:ℕ→ℕ:=fun y=>wt 3 3 r ((y:ℤ)-x) (z y-z x)
  have D:∑y∈U,g y=∑_y∈U,(3:ℕ):=by
    apply sum_congr rfl
    intro y Y
    obtain ⟨L,P⟩:=Q y Y
    unfold g
    rw [wt_exact r 3 (by decide:1<3) L,ite_eq_left P,pow_one]
  simp only [sum_const,smul_eq_mul] at D
  have K:∑y∈U,g y≤load 3 3 r z x:=sum_le_sum_of_subset W
  have J:=load_any (d:=3) G.good.free X R
  rw [D] at K
  norm_num at J
  omega

theorem agreed (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i h e=U₀):
    tint 3 4 z (pos i h e)=tint 3 4 z (pos i h o):=by
  have K:=one_dim G S D N F₁ F₂
  exact z_tint ((pow_dvd_pow _ (by decide:4≤5)).trans K) K

theorem rep (D:Shape z i U₀ V E₀) (h:F):dot z i h (E₀ h+1)=U₀:=by
  rw [D.value,ite_eq_right (by simp)]

end Torus.Pencil.Arbor.Depth.Landing
