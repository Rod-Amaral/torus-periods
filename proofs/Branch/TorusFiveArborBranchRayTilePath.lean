import TorusFiveArborBranchRayTilePair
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

def Walk (z:ℕ→ℤ) (i l:F) (x q y:ℕ):Prop:=
  fits 3 4 3 q ((put i y:ℤ)-put l x) (z (put i y)-z (put l x))

theorem start (G:Clan z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (Y:y<3^3):
    ∃q:ℕ,(q:F)=r ∧ Walk z i l x q y ∧ Bound 3 3 3 q 2 (child z i) y:=by
  obtain ⟨K,L⟩:=aim G.node.tint (I:=i) (L:=l) Y G.ext (G.all _ Y) G.opp E G.ne
  obtain ⟨q,_,U,P⟩:=Sector.extend K L (by decide:0<4)
  exact ⟨q,U,P,anchor_limit G.node.good (put_lt l G.ext) K (by rw [U];exact R) P⟩

theorem agree (G:Clan z f A B i l x) (Y:y<3^3) (W:w<3^3)
    (J:(y:F)=(w:F)) (C:Matrix.next z i y=Matrix.next z i w):
    (3:ℤ)^5∣child z i w-child z i y:=by
  obtain ⟨h,u,U,rfl⟩:=breakdown Y
  obtain ⟨k,v,V,rfl⟩:=breakdown W
  rw [put_cast,put_cast] at J
  subst k
  rw [dy G.good.lip,pow_succ']
  exact mul_dvd_mul_left _ (G.agreed h _ _ U rfl _ V C.symm)

theorem same_slope (G:Clan z f A B i l x)
    (J:(y:F)=(w:F)) (C:(3:ℤ)^5∣child z i w-child z i y)
    (P:Walk z i l x q y) (T:Walk z i l x q' w):(3:ℤ)^2∣(q':ℤ)-q:=by
  have K:Exact 3 0 ((put i w:ℤ)-put l x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast,put_cast] using G.ne
  apply precise K _ (trim T (by decide:2≤4))
  have Y:z (put i w)-z (put l x)≡z (put i y)-z (put l x) [ZMOD (↑(3:ℕ):ℤ)^(2+3)]:=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right,dy G.node.good.lip]
    exact dvd_mul_of_dvd_right C _
  apply (Y.trans (trim P (by decide:2≤4))).trans
  rw [Int.modEq_iff_dvd,←mul_sub,sub_sub_sub_cancel_right,dx,add_comm 2 3,pow_add,mul_assoc]
  apply mul_dvd_mul_left
  apply dvd_mul_of_dvd_right
  rw [pow_succ',pow_one]
  apply mul_dvd_mul_left
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
  exact J
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
