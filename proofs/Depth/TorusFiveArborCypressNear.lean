import TorusFiveArborCypressGate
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

theorem reaches (H:Feasible 3 6 14 z) (S:Silent 3 2 4 (child (child (child z i) h) e))
    (N:l≠i) (X:x<3^3) (Y:y<3^5)
    (Q:(3:ℤ)^4∣z (put l y)-z (put i (put h (put e x)))):
    (3:ℤ)^5∣z (put l y)-z (put i (put h (put e x))):=by
  by_contra K
  have P:=H.restrict i
  have B:=P.restrict h
  have G:=B.restrict e
  have E:tint 3 4 z (put l y)≠tint 3 4 z (put i (put h (put e x))):=
    fun W=>K (equal_tint (p:=3) (m:=4) Q W)
  let r:=(tint 3 4 z (put l y)-tint 3 4 z (put i (put h (put e x))))/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr E) (sub_ne_zero.mpr N)
  have M:Room 3 2 4 (child (child (child z i) h) e):=by
    refine ⟨r,R,?_⟩
    intro u U
    have V:=(S.decide_more (by decide) G 0) _ X _ U (by simp)
    have D:(3:ℤ)^5 ∣ z (put i (put h (put e u)))-z (put i (put h (put e x))):=by
      rw [dy H.lip,dy P.lip,dy B.lip]
      obtain ⟨w,W⟩:=V
      rw [W]
      exact ⟨9*w,by norm_num;ring⟩
    have J:(3:ℤ)^4∣z (put l y)-z (put i (put h (put e u))):=by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub Q ((pow_dvd_pow _ (by decide:4≤5)).trans D)
    have T:=strict H (put_lt h (put_lt e U)) Y N R J (by
      rw [same_digit (d:=4) D]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm)
    rw [load_step P.lip,load_step B.lip] at T
    norm_num only [Nat.reducePow,Nat.reduceAdd] at T ⊢
    omega
  exact price_near G S M

end Torus.Pencil.Arbor.Depth.Cypress
