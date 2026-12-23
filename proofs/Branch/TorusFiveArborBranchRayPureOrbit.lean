import TorusFiveArborBranchRayPureCluster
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

theorem Echo.cross (T:Echo z i E₀ w o h q) (K:z (lone i E₀ o)≡u₀ [ZMOD (243:ℤ)]):
    (z (main i E₀)-u₀)*((lone i E₀ o:ℤ)-w) ≡
      (u₀-z w)*((lone i E₀ h:ℤ)-lone i E₀ o) [ZMOD (243:ℤ)]:=by
  have P₁:=(((Int.ModEq.refl (z (main i E₀))).sub K.symm).trans T.2).mul_right
    ((lone i E₀ o:ℤ)-w)
  have P₂:=((K.symm.sub (Int.ModEq.refl (z w))).trans T.1).mul_right
    ((lone i E₀ h:ℤ)-lone i E₀ o)
  apply P₁.trans
  rw [mul_right_comm _ ((lone i E₀ h:ℤ)-lone i E₀ o)]
  exact P₂.symm

theorem turn (r:F) (R:r≠0):∃h o:F,h≠0 ∧ o≠0 ∧ h≠o ∧
    h-0=r ∧ o-h=r ∧ 0-o=r:=by
  revert r;decide

theorem rotation {c v:F} (N:l≠i) (C:c≠0) (V:v≠0) (P:c≠v)
    (Q:(243:ℤ)∣u₀*(((lone i E₀ 0:ℤ)-put l x)+((lone i E₀ c:ℤ)-put l x)+
      ((lone i E₀ v:ℤ)-put l x))):(81:ℤ)∣u₀:=by
  let L:ℤ:=(i.val:ℤ)-put l x + ((0:F).val:ℤ)+c.val+v.val+
    3*((E₀ 0).val+(E₀ c).val+((E₀ v).val:ℤ))
  have J:(c:F)+v=0:=(show ∀c v:F,c≠0 → v≠0 → c≠v → c+v=0 by decide) c v C V P
  have B:¬(3:ℤ)∣L:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [L,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
      ZMod.natCast_zmod_val,add_assoc]
    norm_num
    rw [show (3:F)=0 by decide,zero_mul,add_zero,J,add_zero]
    intro W
    exact N (sub_eq_zero.mp W).symm
  have A:((lone i E₀ 0:ℤ)-put l x)+((lone i E₀ c:ℤ)-put l x)+
      ((lone i E₀ v:ℤ)-put l x)=3*L:=by
    simp only [lone,pos_add,L];ring
  rw [A,mul_left_comm,show (243:ℤ)=3*3^4 by decide] at Q
  have D:=(mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q
  exact (Nat.prime_iff_prime_int.mp (show Nat.Prime 3 by decide)).pow_dvd_of_dvd_mul_right _ B D

theorem Echo.correction (T:Echo z i E₀ w o h q) (K:(81:ℤ)∣z (lone i E₀ o)-u₀):
    (z (main i E₀)-u₀)*((lone i E₀ o:ℤ)-w) ≡
      (u₀-z w)*((lone i E₀ h:ℤ)-lone i E₀ o) +
      (z (lone i E₀ o)-u₀)*(i.val-(w:ℤ)) [ZMOD (243:ℤ)]:=by
  have P₁:=T.cross (Int.ModEq.refl _)
  have D:(3:ℤ)∣((lone i E₀ h:ℤ)-i.val):=by
    simp only [lone,pos_add,add_sub_cancel_left]
    exact dvd_mul_right _ _
  have P₂:Int.ModEq 243 ((z (lone i E₀ o)-u₀)*((lone i E₀ h:ℤ)-w))
      ((z (lone i E₀ o)-u₀)*(i.val-(w:ℤ))):=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,←mul_sub,sub_sub_sub_cancel_right]
    exact mul_dvd_mul K D
  have Q:=P₁.add P₂
  rw [show (z (main i E₀)-u₀)*((lone i E₀ o:ℤ)-w)=
    (z (main i E₀)-z (lone i E₀ o))*((lone i E₀ o:ℤ)-w) +
    (z (lone i E₀ o)-u₀)*((lone i E₀ h:ℤ)-w) -
    (z (lone i E₀ o)-u₀)*((lone i E₀ h:ℤ)-lone i E₀ o) by ring]
  convert Q.sub (Int.ModEq.refl ((z (lone i E₀ o)-u₀)*((lone i E₀ h:ℤ)-lone i E₀ o))) using 1
  ring

theorem balance (D:Shape z i U₀ V E₀) (G:Node 2 z f A B)
    (S:Solid 3 2 (f ∘ put i) A) (h o:F):
    (81:ℤ)∣z (lone i E₀ h)-z (lone i E₀ o):=
  equal_g G (pos_lt i o _) (S _ (put_lt o (E₀ o).val_lt))
    (pos_lt i h _) (S _ (put_lt h (E₀ h).val_lt)) ((D.alone h).trans (D.alone o).symm)

theorem bias (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B):
    ¬∀h o:F,h≠0 → o≠0 → h≠o → (243:ℤ)∣
      (z (lone i E₀ h)-z (lone i E₀ 0))+(z (lone i E₀ o)-z (lone i E₀ 0)):=by
  intro F₁
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.ne) (sub_ne_zero.mpr N.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  let t:=(U₀-V)/r
  have K:t≠0:=div_ne_zero (sub_ne_zero.mpr J) R
  let u:=z (lone i E₀ 0)
  let a:=z (main i E₀)
  let y:=put l x
  have W (j k:F) (P:k-j=t):(a-u)*((lone i E₀ j:ℤ)-y) ≡
      (u-z y)*((lone i E₀ k:ℤ)-lone i E₀ j) +
        (z (lone i E₀ j)-u)*(i.val-(y:ℤ)) [ZMOD (243:ℤ)]:=by
    obtain ⟨q,_,T⟩:=echo G S D J N X C R E j k (by rw [P];exact (mul_div_cancel₀ _ R).symm)
    exact T.correction (balance D G S j 0)
  obtain ⟨h,o,H,O,L,A₁,A₂,A₃⟩:=turn t K
  have F₂:=((W 0 h A₁).add (W h o A₂)).add (W o 0 A₃)
  have B₁:=F₁ h o H O L
  have B₂:Int.ModEq 243 (((z (lone i E₀ h)-u)+(z (lone i E₀ o)-u))*(i.val-(y:ℤ))) 0:=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left B₁ _)
  rw [←mul_add,←mul_add,
    show (u-z y)*((lone i E₀ h:ℤ)-lone i E₀ 0)+(z (lone i E₀ 0)-u)*(i.val-(y:ℤ))+
      ((u-z y)*((lone i E₀ o:ℤ)-lone i E₀ h)+(z (lone i E₀ h)-u)*(i.val-(y:ℤ)))+
      ((u-z y)*((lone i E₀ 0:ℤ)-lone i E₀ o)+(z (lone i E₀ o)-u)*(i.val-(y:ℤ)))=
      ((z (lone i E₀ h)-u)+(z (lone i E₀ o)-u))*(i.val-(y:ℤ)) by unfold u;ring] at F₂
  have F₃:=rotation N H O L (x:=x) (E₀:=E₀) (Int.modEq_zero_iff_dvd.mp (F₂.trans B₂))
  apply J
  rw [←D.major,←D.alone 0]
  exact z_tint ((pow_dvd_pow _ (by decide:3≤4)).trans F₃) F₃
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
