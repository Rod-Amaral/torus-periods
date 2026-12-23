import TorusFiveArborBranchRayTileHole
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

theorem parallel (G:Clan z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (Q:(q:F)=r) (M:Matrix.next z i w-Matrix.next z i y=r*((w:F)-y)):
    fits 3 2 3 q ((put i w:ℤ)-put i y) (z (put i w)-z (put i y)):=by
  have K:=Sector.adjust (j:=0) (by simp) (line_match G.color Y W M) Q
  rw [fits,dx,dy G.node.good.lip,show 2+3=1+3+1 by decide,pow_succ' _ (1+3),
    mul_left_comm ((↑(3:ℕ):ℤ)^3*q) (↑(3:ℕ):ℤ) ((w:ℤ)-y)]
  exact Int.ModEq.mul_left' K

theorem same_diag (G:Clan z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (Q:(q:F)=r) (M:Matrix.next z i w-Matrix.next z i y=r*((w:F)-y))
    (P:Walk z i l x q y) (T:Walk z i l x q' w):(3:ℤ)^2∣(q':ℤ)-q:=by
  have K:Exact 3 0 ((put i w:ℤ)-put l x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast,put_cast] using G.ne
  apply precise K _ (trim T (by decide:2≤4))
  simpa only [fits,←mul_add,sub_add_sub_cancel] using
    Int.ModEq.add (parallel G Y W Q M) (trim P (by decide:2≤4))

theorem distinct_diag (G:Clan z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (J:(y:F)=(w:F)) (M:Matrix.next z i y≠Matrix.next z i w)
    (P:Walk z i l x q y) (T:Walk z i l x q' w):¬(3:ℤ)^2∣(q':ℤ)-q:=by
  intro L
  have U:=change_slope (j:=0) (s:=2) (by simp) (trim P (by decide:0+2≤4)) L
  have C:=Int.ModEq.sub (trim T (by decide:2≤4)) U
  rw [sub_sub_sub_cancel_right,←mul_sub,sub_sub_sub_cancel_right,dy G.node.good.lip,dx] at C
  have D:(↑(3:ℕ):ℤ)^(2+3)∣(↑(3:ℕ):ℤ)^3*q'*(↑(3:ℕ)*((w:ℤ)-y)):=by
    rw [add_comm 2 3,pow_add,mul_assoc]
    apply mul_dvd_mul_left
    apply dvd_mul_of_dvd_right
    rw [pow_succ',pow_one]
    apply mul_dvd_mul_left
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    exact J
  have H:=C.dvd_iff.mpr D
  rw [show 2+3=3+1+1 by decide,pow_succ'] at H
  exact M ((G.color.diff Y W).mpr ((mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp H))
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
