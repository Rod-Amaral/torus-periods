import TorusFiveArborCypressTop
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

theorem match_digit (V:(3:ℤ)^d∣z (put l y)-z (put i x))
    (Q:tint 3 d z (put l y)-tint 3 d z (put i x)=r*(l-i)):
    matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
  apply tint_match (U:=(put l y:ℤ)-put i x)
  · simpa only [Nat.zero_add,Nat.cast_ofNat] using V
  · simp
  simpa only [Nat.zero_add,Int.cast_sub,Int.cast_natCast,put_cast] using Q

theorem same_digit (V:(3:ℤ)^(d+1)∣z y-z x):
    tint 3 d z y=tint 3 d z x:=by
  obtain ⟨u,Q⟩:=V
  have E:z y=z x+(3:ℤ)^d*(3*u):=by rw [pow_succ] at Q;linear_combination Q
  have N:(3:ℤ)^d≠0:=by positivity
  simp [tint,E,Int.add_mul_ediv_left _ _ N,show (3:F)=0 by decide]

theorem strict (H:Feasible 3 (a+2) n z) (X:x<3^(a+1)) (Y:y<3^(a+1)) (N:l≠i)
    (R:r≠0) (V:(3:ℤ)^d∣z (put l y)-z (put i x))
    (Q:tint 3 d z (put l y)-tint 3 d z (put i x)=r*(l-i)):
    load (a+1) d r (child z i) x<3^a:=by
  have B:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip,pow_succ] at B
  have K:0<cross (a+1) d r z i x:=by
    unfold cross
    apply sum_pos' (fun _ _=>Nat.zero_le _)
    refine ⟨l,mem_univ _,?_⟩
    apply sum_pos' (fun _ _=>Nat.zero_le _)
    exact ⟨y,mem_range.mpr Y,by simp [N,match_digit V Q]⟩
  omega

end Torus.Pencil.Arbor.Depth.Cypress
