import TorusFiveArborBranchRayTileSplit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

variable {v₂:F→ℕ}

theorem bias (G:Clan z f A B i l x) (D:Rows54 (Matrix.next z i) U₀ V E₀)
    (Y:∀j:F,v₂ j∈part (Matrix.next z i) j (E₀ j) V):
    ¬(243:ℤ)∣(child z i (v₂ 1)-child z i (v₂ 0))+(child z i (v₂ 2)-child z i (v₂ 0)):=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  let d:=(U₀-V)/r
  have K (j:F):U₀-V=r*((j+d)-j):=by simp [d,mul_div_cancel₀ _ R]
  choose w W using D.point
  choose p Q T Z using fun j:F=>edge G R E D (K j) (Y j) (W (j+d))
  have F₁ (u v:F) (N:u≠v):¬(3:ℤ)^2∣(p v:ℤ)-p u:=
    separated G (part_info (Y u)).1 (part_info (Y v)).1
      (by rw [part_index (Y u),part_index (Y v)];exact N)
      ((part_info (Y u)).2.1.trans (part_info (Y v)).2.1.symm)
      (T u) (T v) (by rwa [Q])
  have M (j:F):Int.ModEq 243 (child z i (w 0)-child z i (v₂ j))
      (27*((p j:ℤ)*(pivot E₀ (j+d)-pivot E₀ j))):=by
    rw [←mul_assoc]
    apply Int.ModEq.trans _ (Z j)
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    exact G.whole (U₀:=U₀) (fun u=>(D.five u).ge) _ (W 0).lt (W 0).color
      _ (W (j+d)).lt (W (j+d)).color
  have F₂:=sum_mod M
  rw [←mul_sum] at F₂
  have F₃:=F₂.dvd_iff.mpr (mul_dvd_mul_left 27 (pivot_sum E₀ d p Q F₁))
  rw [three_int] at F₃
  intro L
  have U:(81:ℤ)∣child z i (w 0)-child z i (v₂ 0):=by omega
  have C:Matrix.next z i (v₂ 0)=Matrix.next z i (w 0):=
    (G.color.diff (part_info (Y 0)).1 (W 0).lt).mpr U
  rw [(part_info (Y 0)).2.1,(W 0).color] at C
  exact D.diff C.symm
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
