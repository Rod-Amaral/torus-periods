import TorusFiveArborBranchRayPureMotion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

theorem internal (G:Node 2 z f A B)
    (Q:(q:F)=r) (P:fits 3 2 2 q ((put l y:ℤ)-put l x) (z (put l y)-z (put l x))):
    matchAt 3 2 0 r ((y:ℤ)-x) (child z l y-child z l x):=by
  rw [fits,dx,dy G.good.lip,show 2+2=1+2+1 by decide,pow_succ' _ (1+2),
    mul_left_comm ((↑(3:ℕ):ℤ)^2*q) (↑(3:ℕ):ℤ) ((y:ℤ)-x)] at P
  apply one_digit Q
  exact Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) P

theorem clustered (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (Y:y<9) (F₁:f (put l y)=B):
    (y:F)=x:=by
  by_contra Z
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.ne) (sub_ne_zero.mpr N.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  let h:=(U₀-V)/r
  have K:h≠0:=div_ne_zero (sub_ne_zero.mpr J) R
  have W:U₀-V=r*(h-0):=by rw [sub_zero,mul_div_cancel₀ _ R]
  obtain ⟨q,Q,T⟩:=echo G S D J N X C R E 0 h W
  obtain ⟨t,P,L⟩:=echo G S D J N Y F₁ R E 0 h W
  have V₁:=precision K L T
  have V₂:=change_slope (j:=0) (s:=2) (by simp) (trim L.1 (by decide:0+2≤3)) V₁
  have V₃:fits 3 2 2 q ((put l y:ℤ)-put l x) (z (put l y)-z (put l x)):=by
    simpa only [fits,←mul_sub,sub_sub_sub_cancel_left] using
      Int.ModEq.sub (trim T.1 (by decide:2≤3)) V₂
  have H:Exact 3 0 ((y:ℤ)-x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using Z
  have V₄:=point_cost (by decide:0<2) Y H (internal G Q V₃)
  have U:=load_any (d:=2) G.good.free (put_lt (a:=2) l X) R
  have B₁:=G.tint.count (i:=l) X C N.symm E
  have B₂:mass 3 2 2 z l x r i≤cross 2 2 r z l x:=
    single_le_sum (f:=mass 3 2 2 z l x r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  rw [full_size S] at B₁
  rw [load_step G.good.lip] at U
  norm_num at U V₄ B₁
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
