import TorusFiveArborBranchRayPureHush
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

theorem entry (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (X:x<27) (C:f x=A) (I:(x:F)=l) (P:U₀-tint 3 3 z x=(q:F)*(i-l)):
    fits 3 1 3 q ((i.val:ℤ)-x) (z (main i E₀)-z x):=by
  obtain ⟨u,T,K⟩:=tint_diff (p:=3) (m:=3)
    (pre G X C (pos_lt i 0 (E₀ 0+1)) (S _ (put_lt 0 (E₀ 0+1).val_lt)))
  have J:u≡q*((i.val:ℤ)-x) [ZMOD (↑(3:ℕ):ℤ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff]
    change (u:F)=tint 3 3 z (main i E₀)-tint 3 3 z x at K
    rw [K,D.major,P]
    simp [I]
  change z (main i E₀)-z x=↑(3:ℕ)^3*u at T
  rw [fits,T,show 1+3=3+1 by decide,pow_succ,mul_assoc]
  exact J.mul_left'

theorem aim_at (D:Shape z i U₀ V E₀) (G:Node 2 z f A B)
    (S:Solid 3 2 (f ∘ put i) A) (J:U₀≠V) (K:o≠E₀ e)
    (T:fits 3 2 3 q ((i.val:ℤ)-x+3^1*e.val) (z (main i E₀)-z x)):
    fits 3 2 3 q ((pos i e o:ℤ)-x) (z (pos i e o)-z x):=by
  have K₁:Int.ModEq 243 (z (pos i e o)-z x) (z (main i E₀)-z x):=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    exact D.cong G S J K
  apply K₁.trans
  apply Int.ModEq.trans T
  rw [Int.modEq_iff_dvd,←mul_sub,pos_add,
    show i.val+3*(e.val+3*(o.val:ℤ))-x-(i.val-x+3^1*(e.val:ℤ))=3^2*o.val by ring,
    mul_assoc,mul_left_comm (q:ℤ),←mul_assoc]
  exact dvd_mul_right _ _

theorem forced (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (O:Out z f A) (N:l≠i)
    (X:x<27) (C:f x=A) (I:(x:F)=l) (T:Complete 1 3 z x):
    tint 3 3 z x=U₀:=by
  by_contra K
  let r:=(U₀-tint 3 3 z x)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm K)) (sub_ne_zero.mpr N.symm)
  obtain ⟨q,Q,B₁⟩:=O r R _ X C
  have P:U₀-tint 3 3 z x=(q:F)*(i-l):=by
    rw [Q]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  obtain ⟨e,W⟩:=liftSlot (by rw [Q];exact R:(q:F)≠0) (entry G S D X C I P)
  have E:¬(3:ℤ)∣(pos i e (E₀ e+1):ℤ)-x:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [pos,put_cast,I] using N
  exact T.avoid (pos_lt i e _) E B₁ (aim_at D G S J (by simp) W)
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
