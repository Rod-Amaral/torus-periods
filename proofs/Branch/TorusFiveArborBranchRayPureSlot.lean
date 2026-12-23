import TorusFiveArborBranchRayPureDuo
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

theorem liftSlot (Q:(q:F)≠0) (P:fits 3 s d q I₀ J₀):
    ∃k:F,fits 3 (s+1) d q (I₀+3^s*(k.val:ℤ)) J₀:=by
  obtain ⟨u,T⟩:=Int.modEq_iff_dvd.mp P.symm
  let k:F:=(u:F)/q
  have E:u≡q*(k.val:ℤ) [ZMOD (↑(3:ℕ):ℤ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff]
    simp [k,mul_div_cancel₀ _ Q]
  refine ⟨k,?_⟩
  have V:=E.mul_left' (c:=(↑(3:ℕ):ℤ)^(s+d))
  rw [fits,show s+1+d=s+d+1 by omega,pow_succ,mul_add,
    show J₀=↑(3:ℕ)^(s+d)*u+↑(3:ℕ)^d*q*I₀ from sub_eq_iff_eq_add.mp T,add_comm (_*u:ℤ)]
  apply Int.ModEq.add (Int.ModEq.refl _)
  convert V using 1
  norm_num [pow_add]
  ring

def lone (i:F) (e:F→F) (j:F):ℕ:=pos i j (e j)
def main (i:F) (e:F→F):ℕ:=pos i 0 (e 0+1)

theorem Shape.alone (D:Shape z i U₀ V E₀) (j:F):tint 3 3 z (lone i E₀ j)=V:=by
  change dot z i j (E₀ j)=V
  rw [D.value,ite_eq_left rfl]

theorem Shape.major (D:Shape z i U₀ V E₀):tint 3 3 z (main i E₀)=U₀:=by
  change dot z i 0 (E₀ 0+1)=U₀
  rw [D.value,ite_eq_right (by simp)]

theorem Shape.cong (D:Shape z i U₀ V E₀) (G:Node 2 z f A B)
    (S:Solid 3 2 (f ∘ put i) A) (N:U₀≠V) (K:o≠E₀ h):
    (3:ℤ)^5∣z (pos i h o)-z (main i E₀):=by
  apply duet G S D N D.major
  rw [D.value,ite_eq_right K]

theorem hop (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (W:U₀-V=(q:F)*(h-e)):
    fits 3 2 2 q ((pos i h 0:ℤ)-lone i E₀ e) (z (main i E₀)-z (lone i E₀ e)):=by
  obtain ⟨u,T,K⟩:=tint_diff (p:=3) (m:=3)
    (pre G (pos_lt i e (E₀ e)) (S _ (put_lt e (E₀ e).val_lt))
      (pos_lt i 0 (E₀ 0+1)) (S _ (put_lt 0 (E₀ 0+1).val_lt)))
  let v:ℤ:=(put h (0:F).val:ℤ)-put e (E₀ e).val
  have J:u≡q*v [ZMOD (↑(3:ℕ):ℤ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff]
    change (u:F)=tint 3 3 z (main i E₀)-tint 3 3 z (lone i E₀ e) at K
    rw [K,D.major,D.alone,W]
    simp [v,put_cast]
  change z (main i E₀)-z (lone i E₀ e)=↑(3:ℕ)^3*u at T
  rw [fits,T,lone,pos,pos,dx,show 2+2=3+1 by decide,pow_succ]
  convert (Int.ModEq.mul_left' J (c:=(↑(3:ℕ):ℤ)^3)) using 1
  unfold v
  ring
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
