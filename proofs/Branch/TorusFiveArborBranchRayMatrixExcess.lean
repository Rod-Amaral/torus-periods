import TorusFiveArborBranchRayMatrixEqual
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

theorem Clan.no_six (G:Clan z f A B i l x) (Q:∀h:F,num z i h U₀=6):False:=by
  obtain ⟨w,W,C,P⟩:=G.equal Q
  have K:=G.sibling Q G.ne
  obtain ⟨y,Y⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<18) K)
  obtain ⟨U,L⟩:=mem_filter.mp Y
  have V:=mem_range.mp U
  have Z:=(G.node.tint.diff (put_lt i W) (put_lt l V)).mp ((G.all _ W).trans L.symm)
  have D (a:ℕ) (H:a<3^3):Related 4 z (put l y) (put i a):=by
    by_contra J
    obtain ⟨r,R,M⟩:=Halves.slope (agree_digit G.node.tint A) G.ne.symm V H L (G.all _ H) J
    have I:Exact 3 0 ((put i a:ℤ)-put l y):=by
      refine ⟨by simp,?_⟩
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simpa only [Int.cast_natCast,put_cast] using G.ne
    have E:=point_cost (by decide:0<4) (put_lt i H) I M
    have N:=toll_ge (put_lt l V) Z r
    rw [G.vanish Q W C R (P r R)] at N
    exact (by decide:¬(3:ℕ)^0≤0) (E.trans N)
  apply G.variant U₀
  intro u Y₁
  apply Eq.trans _ C
  apply (G.color.diff Y₁ W).mpr
  have J:=dvd_sub (D w W) (D u Y₁)
  rw [sub_sub_sub_cancel_right,dy G.node.good.lip,pow_succ'] at J
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp J
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
