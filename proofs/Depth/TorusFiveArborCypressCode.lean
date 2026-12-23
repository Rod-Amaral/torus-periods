import TorusFiveArborCypressNear
namespace Torus.Pencil.Arbor.Depth.Cypress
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
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}

theorem advance (H:Feasible 3 4 12 z) (N:l≠i) (Y:y<3^3)
    (Q:∀u<3^3,(3:ℤ)^d∣z (put l u)-z (put i x))
    (W:∀u<3^3,(3:ℤ)^(d+1)∣z (put l y)-z (put l u))
    (T:∀r:F,r≠0→load 4 d r z (put i x)<27):
    (3:ℤ)^(d+1)∣z (put l y)-z (put i x):=by
  by_contra K
  have E:tint 3 d z (put l y)≠tint 3 d z (put i x):=
    fun W=>K (equal_tint (p:=3) (m:=d) (Q y Y) W)
  let r:=(tint 3 d z (put l y)-tint 3 d z (put i x))/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr E) (sub_ne_zero.mpr N)
  have B:=T r R
  rw [load_step H.lip] at B
  have J:27≤cross 3 d r z i x:=by
    unfold cross
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
    have L:∑_u∈range (3^3), (1:ℕ)=27:=by simp
    rw [←L]
    apply sum_le_sum
    intro u U
    have M:=mem_range.mp U
    rw [ite_eq_left ⟨N,match_digit (Q u M) (by
      rw [←same_digit (W u M)]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm)⟩]
  omega

end Torus.Pencil.Arbor.Depth.Cypress
