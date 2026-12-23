import TorusFiveArborBranchRayTileCluster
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

theorem separated (G:Clan z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (J:(y:F)≠(w:F)) (M:Matrix.next z i y=Matrix.next z i w)
    (P:Walk z i l x q y) (T:Walk z i l x q' w)
    (Q:(q':F)≠0):¬(3:ℤ)^2∣(q':ℤ)-q:=by
  intro L
  have U:=change_slope (j:=0) (s:=2) (by simp) (trim P (by decide:0+2≤4)) L
  have C:=Int.ModEq.sub (trim T (by decide:2≤4)) U
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right,dy G.node.good.lip,dx,
    show 2+3=3+1+1 by decide,pow_succ',mul_left_comm ((↑(3:ℕ):ℤ)^3*q') (↑(3:ℕ):ℤ) ((w:ℤ)-y)] at C
  have H:=Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) C
  have K:=H.dvd_iff.mp ((G.color.diff Y W).mp M)
  rw [pow_succ,mul_assoc] at K
  have Z:=(mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)^3≠0)).mp K
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast] at Z
  exact mul_ne_zero Q (sub_ne_zero.mpr J.symm) Z

theorem pivot_sum (e:F→F) (d:F) (p:F→ℕ)
    (Q:∀j:F,(p j:F)=r) (K:∀u v:F,u≠v → ¬(3:ℤ)^2∣(p v:ℤ)-p u):
    (9:ℤ)∣∑j:F,(p j:ℤ)*(pivot e (j+d)-pivot e j):=by
  have S:=slope_sum Q K
  have U:∑j:F,(pivot e (j+d)-pivot e j)=0:=by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight d) (pivot e))
  let q:F→ℤ:=fun j=>(p j:ℤ)-r.val
  let V:F→ℤ:=fun j=>pivot e (j+d)-pivot e j
  have R₀:(9:ℤ)∣∑j:F,q j:=by
    rw [Int.modEq_iff_dvd] at S
    simp only [q,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    norm_num
    rwa [←neg_sub,dvd_neg]
  have D:(9:ℤ)∣∑j:F,q j*(V j-d.val):=by
    apply Finset.dvd_sum
    intro j _
    have E:(↑(3:ℕ):ℤ)∣q j:=by
      unfold q
      rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simp [Q]
    have F₁:(↑(3:ℕ):ℤ)∣V j-d.val:=by
      rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simp [V,pivot_mod]
    exact mul_dvd_mul E F₁
  rw [show (∑j:F,(p j:ℤ)*(pivot e (j+d)-pivot e j))=
      (∑j:F,q j*(V j-d.val))+(∑j:F,q j)*d.val+r.val*∑j:F,(pivot e (j+d)-pivot e j) by
        rw [sum_mul,mul_sum,←sum_add_distrib,←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        unfold q V
        ring,U,mul_zero,add_zero]
  exact dvd_add D (dvd_mul_of_dvd_left R₀ _)
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
