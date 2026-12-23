import TorusFiveArborBranchRayMatrixCluster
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

theorem Clan.rigid (G:Clan z f A B i l x)
    (Q:matrix (lowerg z i h) 1 e U₀≤1 ∨
      (0<rays (matrix (lowerg z i h) 1) e U₀ 1 ∧ 0<rays (matrix (lowerg z i h) 1) e U₀ 2))
    (Y:y∈setOf (lowerg z i h) U₀ e) (W:w∈setOf (lowerg z i h) U₀ e):
    tint 3 3 (base z i h) w=tint 3 3 (base z i h) y:=by
  rcases Q with L|L
  · rw [←size] at L
    rw [card_le_one.mp L w W y Y]
  obtain ⟨v,V,rfl⟩:=mem_image.mp Y
  obtain ⟨u,U,rfl⟩:=mem_image.mp W
  obtain ⟨V,C⟩:=mem_filter.mp V
  obtain ⟨U,J⟩:=mem_filter.mp U
  have H:=G.good.restrict h
  have T:=G.color.down G.good.lip h
  have V₁:v<3^1:=mem_range.mp V
  have U₁:u<3^1:=mem_range.mp U
  have P:=(T.diff (put_lt e V₁) (put_lt e U₁)).mp (C.trans J.symm)
  apply z_tint P
  by_cases K:u=v
  · subst u;rw [sub_self];exact dvd_zero _
  have E:Exact 3 0 ((u:ℤ)-v):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    intro Z
    have :=congrArg ZMod.val Z
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using V₁:v<3),
      Nat.mod_eq_of_lt (by simpa using U₁:u<3)] at this
    exact K this.symm
  let Z:=child (base z i h) e
  have P₁:(3:ℤ)^(0+2)∣Z u-Z v:=by
    rw [dy H.lip] at P
    change (↑(3:ℕ):ℤ)^(2+1)∣↑(3:ℕ)*(Z u-Z v) at P
    rw [pow_succ'] at P
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp P
  by_contra D
  have Q₁:¬(3:ℤ)^(0+1+2)∣Z u-Z v:=by
    intro N
    apply D
    rw [dy H.lip,pow_succ']
    exact mul_dvd_mul_left _ N
  obtain ⟨ρ,R,F₁⟩:=Pure.sign (d:=2) E P₁ Q₁
  have B₁:=point_cost (by decide:0<1) U₁ E F₁
  have B₂:=load_any (d:=2) H.free (put_lt e V₁) R
  rw [load_step H.lip] at B₂
  have B₃:0<rays (matrix (lowerg z i h) 1) e U₀ ρ:=by
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) ρ R with rfl|rfl
    · exact L.1
    exact L.2
  have W:0<cross 1 2 ρ (base z i h) e v:=lt_of_lt_of_le B₃ (cross_two T V₁ C ρ)
  change 3^0≤load 1 2 ρ (child (child (child z i) h) e) v at B₁
  unfold base at W
  norm_num at B₁ B₂
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
