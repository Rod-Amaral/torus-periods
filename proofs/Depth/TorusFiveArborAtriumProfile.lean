import TorusFiveArborAtriumBalance
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}

-- Adapted from TorusFiveArborBranchRayMatrixEqual for a row with two exterior colors.
theorem Pane.vanish (G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6)
    (W:w<3^3) (C:BranchRay.Matrix.next z i w=U₀)
    (R:r≠0) (E:Flow.toll 3 4 z (put i w) 4 r≤(fan 3 4 r z i w).card):
    Flow.toll 3 4 z (put i w) 4 r=0:=by
  have M:=agree_digit G.color U₀
  change PartialPrefix 3 3 4 (child z i) (tint 3 4 z ∘ put i) U₀ at M
  have J:=G.volume Q
  change groupSize 3 3 (tint 3 4 z ∘ put i) U₀=18 at J
  have V:=fan_side G.node.shield G.node.good.lip M (d:=4) (by decide) le_rfl (by decide)
    W (G.all _ W) C R
  by_contra! L
  obtain ⟨h,N,y,Y,D⟩:=fan_witness (lt_of_lt_of_le (Nat.pos_of_ne_zero L) E)
  have T:=Halves.mass_cost N.symm Y W C M le_rfl D G.node.good.lip
  have Z:=(G.node.tint.diff (put_lt i W) (put_lt h Y)).mp (match_share G.node.tint W Y D).symm
  have I:=toll_ge (put_lt h Y) Z r
  norm_num only [Nat.reduceAdd,Nat.reducePow] at T V I
  omega


-- Adapted from TorusFiveArborBranchRayMatrixExcess for a row with two exterior colors.
theorem Pane.no_six (G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6):False:=by
  obtain ⟨w,W,C,P⟩:=G.equal Q
  obtain ⟨o,O,S⟩:=G.friend
  let y:ℕ:=0
  have V:y<3^3:=by unfold y; decide
  have L:=S y V
  have Z:=(G.node.tint.diff (put_lt i W) (put_lt o V)).mp ((G.all _ W).trans L.symm)
  have D (a:ℕ) (H:a<3^3):Related 4 z (put o y) (put i a):=by
    by_contra J
    obtain ⟨r,R,M⟩:=Halves.slope (agree_digit G.node.tint A) O.symm V H L (G.all _ H) J
    have I:Exact 3 0 ((put i a:ℤ)-put o y):=by
      refine ⟨by simp,?_⟩
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simpa only [Int.cast_natCast,put_cast] using O
    have E:=point_cost (by decide:0<4) (put_lt i H) I M
    have N:=toll_ge (put_lt o V) Z r
    rw [G.vanish Q W C R (P r R)] at N
    exact (by decide:¬(3:ℕ)^0≤0) (E.trans N)
  apply G.variant U₀
  intro u Y₁
  apply Eq.trans _ C
  apply (G.color.diff Y₁ W).mpr
  have J:=dvd_sub (D w W) (D u Y₁)
  rw [sub_sub_sub_cancel_right,dy G.node.good.lip,pow_succ'] at J
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp J


-- Adapted from TorusFiveArborBranchRayMatrixProfile for a row with two exterior colors.
theorem Pane.profile (G:Pane z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    classification (matrix (BranchRay.Matrix.next z i) 2) r:=by
  have K:=profiles _ (G.rows 0).1 _ (G.rows 1).1 _ R
  rw [read_back (M:=matrix (BranchRay.Matrix.next z i) 2) (fun j=>col_sum (BranchRay.Matrix.next z i ∘ put j) 2)
    (G.lines R E)] at K
  exact K (G.rows 2).1 (fun _ _ I=>rays_bound G.good G.color I (neg_ne_zero.mpr R))
    (fun _=>G.no_six)

end Torus.Pencil.Arbor.Depth.Atrium
