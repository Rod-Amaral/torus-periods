import TorusFiveArborBranchRayApexSeparate
namespace Torus.Pencil.Arbor.Depth.BranchRay.Apex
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

theorem hop (G:Surface z ι)
    (D:Shape z i U₀ V E₀) (W:U₀-V=(q:F)*(h-e)):
    fits 3 2 2 q ((pos i h 0:ℤ)-lone i E₀ e) (z (main i E₀)-z (lone i E₀ e)):=by
  obtain ⟨u,T,K⟩:=tint_diff (p:=3) (m:=3)
    (G.pre _ (pos_lt i e (E₀ e)) _ (pos_lt i 0 (E₀ 0+1)))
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

theorem virtual (G:Surface z ι) (S:Separate z i q) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (Q:(q:F)≠0) (W:U₀-V=(q:F)*(h-e)):
    fits 3 3 2 q ((lone i E₀ h:ℤ)-lone i E₀ e) (z (main i E₀)-z (lone i E₀ e)):=by
  obtain ⟨k,K⟩:=liftSlot Q (hop G D W)
  rw [show (pos i h 0:ℤ)-lone i E₀ e+3^2*k.val=(pos i h k:ℤ)-lone i E₀ e by
      simp only [pos_add,show (0:F).val=0 by decide,Nat.cast_zero];ring] at K
  by_cases L:k=E₀ h
  · subst k;exact K
  have Y:fits 3 3 2 q ((pos i h k:ℤ)-lone i E₀ e) (z (pos i h k)-z (lone i E₀ e)):=by
    apply Int.ModEq.trans _ K
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    rw [←neg_sub]
    apply dvd_neg.mpr
    apply duet G D J D.major
    rw [D.value,ite_eq_right L]
  have E:=S _ (put_lt e (E₀ e).val_lt) _ (put_lt h k.val_lt) Y
  obtain ⟨rfl,rfl⟩:=(pos_eq i h k e (E₀ e)).mp (congrArg (put i) E)
  exact (L rfl).elim

theorem Block.impossible (G:Block z f A B i l x):False:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  have H:=G.surface R E
  obtain ⟨a,b,e,D⟩:=classify H 0
  have J:=unequal H D
  obtain ⟨q,Q,S⟩:=G.separation R E 0
  let t:=(a-b)/r
  have K:t≠0:=div_ne_zero (sub_ne_zero.mpr J) R
  let M:=main 0 e
  let Z:=lone 0 e
  let v:=lower z i
  have W (j k:F) (P:k-j=t):v M-v (Z 0) ≡
      ↑(3:ℕ)^2*(q:ℤ)*((Z k:ℤ)-Z j) [ZMOD (243:ℤ)]:=by
    apply Int.ModEq.trans _ (virtual H S D J (by rw [Q];exact R) (h:=k) (e:=j)
      (by rw [P,Q];exact (mul_div_cancel₀ _ R).symm))
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_left]
    exact lone_constant H D 0 j
  obtain ⟨h,o,_,_,_,A₁,A₂,A₃⟩:=turn t K
  have D₁:=((W 0 h A₁).add (W h o A₂)).add (W o 0 A₃)
  rw [←mul_add,←mul_add,
    show (Z h:ℤ)-Z 0+((Z o:ℤ)-Z h)+((Z 0:ℤ)-Z o)=0 by ring,mul_zero,
    Int.modEq_zero_iff_dvd] at D₁
  have J₁:(3:ℤ)^4∣v M-v (Z 0):=by norm_num;omega
  apply J
  rw [←D.major,←D.alone 0]
  exact z_tint ((pow_dvd_pow _ (by decide:3≤4)).trans J₁) J₁
end Torus.Pencil.Arbor.Depth.BranchRay.Apex
