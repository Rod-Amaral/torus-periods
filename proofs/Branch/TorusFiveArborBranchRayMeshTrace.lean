import TorusFiveArborBranchRayMeshAffine
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

variable {v₂:F→F→ℕ}

theorem trit (G:Clan z f A B i l x) (Y:At (Matrix.next z i) h V y)
    (W:At (Matrix.next z i) o V w)
    (K:tint 3 4 (child z i) w=tint 3 4 (child z i) y):
    (243:ℤ)∣child z i w-child z i y:=
  equal_tint ((G.color.diff Y.lt W.lt).mp (Y.color.trans W.color.symm)) K

theorem single (G:Clan z f A B i l x)
    (W:∀j u:F,At (Matrix.next z i) j u (v₂ j u))
    (M:Int.ModEq 243 (Tile.trace z i v₂ h-Tile.trace z i v₂ 0) (81*(r.val:ℤ)*h.val))
    (U:∀u:F,u≠V → tint 3 4 (child z i) (v₂ h u)=tint 3 4 (child z i) (v₂ 0 u)):
    tint 3 4 (child z i) (v₂ h V)-tint 3 4 (child z i) (v₂ 0 V)=r*h:=by
  have K:(243:ℤ)∣∑u∈univ.erase V,(child z i (v₂ h u)-child z i (v₂ 0 u)):=by
    apply Finset.dvd_sum
    intro u H
    exact trit G (W 0 u) (W h u) (U u (mem_erase.mp H).1)
  unfold Tile.trace at M
  rw [←sum_sub_distrib,←add_sum_erase _ _ (mem_univ V),Int.modEq_iff_dvd] at M
  have J:(↑(3:ℕ):ℤ)^4∣child z i (v₂ h V)-child z i (v₂ 0 V):=
    (G.color.diff (W 0 V).lt (W h V).lt).mp ((W 0 V).color.trans (W h V).color.symm)
  obtain ⟨u,T,P⟩:=tint_diff (p:=3) (m:=4) J
  have D:(3:ℤ)∣(r.val:ℤ)*h.val-u:=by
    rw [mul_assoc,T] at M
    have H:=dvd_add M K
    rw [sub_add_eq_sub_sub,sub_add_cancel] at H
    change (243:ℤ)∣81*(r.val*h.val) - 81*u at H
    rw [←mul_sub,show (243:ℤ)=81*3 by decide] at H
    exact (mul_dvd_mul_iff_left (by decide:(81:ℤ)≠0)).mp H
  rw [←show (↑(3:ℕ):ℤ)=3 by rfl,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at D
  simpa only [P,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] using D

theorem rotating (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i)
    (R:r≠0) (P:∀j u:F,matrix (Matrix.next z i) 2 j u=if u=U₀-r*j then 1 else 4)
    (W:∀j u:F,At (Matrix.next z i) j u (v₂ j u)) (j u:F):
    tint 3 4 (child z i) (v₂ j u)=tint 3 4 (child z i) (v₂ 0 u):=by
  by_contra Z
  have J:j≠0:=by intro L;subst j;exact Z rfl
  have D:cells z f A i u=9:=by
    rw [cells_eq _ G.all,matrix_sum _ 2,sumcol,P,P,P]
    exact (show ∀j r u:F,r≠0 →
      (if j=u-r*0 then (1:ℕ) else 4)+(if j=u-r*1 then 1 else 4)+
      (if j=u-r*2 then 1 else 4)=9 by decide) u r U₀ R
  let c:F→F:=fun j=>tint 3 4 (child z i) (v₂ j u)
  let d:=(c j-c 0)/(j-0)
  have T:d≠0:=div_ne_zero (sub_ne_zero.mpr Z) (sub_ne_zero.mpr J)
  have E:c j-c 0=d*(j-0):=(div_mul_cancel₀ _ (sub_ne_zero.mpr J)).symm
  have K:=Tile.weight G (W 0 u) (W j u) J (trit_match G (W 0 u) (W j u) E)
  have V:=Tile.weight G (W j u) (W 0 u) J.symm (trit_match G (W j u) (W 0 u)
    (show c 0-c j=d*(0-j) by linear_combination -E))
  have L (w:F):load 3 4 d (child z i) (v₂ w u)≤3:=by
    have H:=cap G G' N T (W w u).lt (W w u).color
    have :=short_one G G' N (u+d*(l-i))
    rw [D] at H
    omega
  have Y:=K.trans (L 0)
  have B₁:=V.trans (L j)
  rw [num,P] at Y B₁
  have H:u=U₀-r*j:=by split at Y <;> first | assumption | omega
  have O:u=U₀-r*0:=by split at B₁ <;> first | assumption | omega
  exact J (mul_left_cancel₀ R (sub_right_inj.mp (H.symm.trans O)))
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
