import TorusFiveArborBranchRayTileSingle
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

theorem squeeze (G:Clan z f A B i l x) (Y:y<3^3)
    (R:r≠0) (E:A-B=r*(i-l)) (Q:(q:F)=r)
    (P:Walk z i l x q u) (T:Walk z i l y q' u) (K:¬(3:ℤ)∣I₀)
    (D:fits 3 2 3 q I₀ J₀) (D':fits 3 2 3 q' I₀ J₀):(y:F)=x:=by
  by_contra Z
  have K₁:Exact 3 0 I₀:=⟨by simp,by rw [pow_one];exact K⟩
  have V₁:=precise K₁ D' D
  have V₂:=change_slope (j:=0) (s:=2) (by simp) (trim T (by decide:0+2≤4)) V₁
  have V₃:fits 3 2 3 q ((put l y:ℤ)-put l x) (z (put l y)-z (put l x)):=by
    simpa only [fits,←mul_sub,sub_sub_sub_cancel_left] using
      Int.ModEq.sub (trim P (by decide:2≤4)) V₂
  have F₁:matchAt 3 3 0 r ((y:ℤ)-x) (child z l y-child z l x):=by
    rw [fits,dx,dy G.node.good.lip,show 2+3=1+3+1 by decide,pow_succ' _ (1+3),
      mul_left_comm ((↑(3:ℕ):ℤ)^3*q) (↑(3:ℕ):ℤ) ((y:ℤ)-x)] at V₃
    apply one_digit Q
    exact Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) V₃
  have H:Exact 3 0 ((y:ℤ)-x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using Z
  have V₄:=point_cost (by decide:0<3) Y H F₁
  have U:=load_any (d:=3) G.node.good.free (put_lt (a:=3) l G.ext) R
  have B₁:=anchor_count G.node.tint (i:=l) G.ext G.opp G.ne.symm E
  rw [full_size G.all] at B₁
  rw [load_step G.node.good.lip] at U
  norm_num at U V₄ B₁
  omega

theorem pivot_diff (e:F→F) (N:h≠h'):¬(3:ℤ)∣pivot e h-pivot e h':=by
  rw [←show (↑(3:ℕ):ℤ)=3 by rfl,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,
    pivot_mod,pivot_mod]
  exact N.symm

theorem tight441 (G:Clan z f A B i l x) (P:cyclic441 (matrix (Matrix.next z i) 2) r')
    (Y:y<3^3) (C:f (put l y)=B):(y:F)=x:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  have G':Clan z f A B i l y:=⟨G.node,G.all,G.ne,Y,C,G.budget⟩
  obtain ⟨u,M⟩:=P
  obtain ⟨a,e,D⟩:=build G (E₀:=fun j=>u-r'*j) M
  choose v W using D.point
  obtain ⟨q,Q,T,_⟩:=start G R E (W 0 0).lt
  obtain ⟨q',_,T',_⟩:=start G' R E (W 0 0).lt
  have J:=notice G R E M
  exact squeeze G Y R E Q T T' (pivot_diff e (by decide:(1:F)≠0))
    (connect G R E D J W T 1) (connect G' R E D J W T' 1)
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
