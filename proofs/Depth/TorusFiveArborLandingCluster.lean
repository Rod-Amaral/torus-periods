import TorusFiveArborLandingPairs
namespace Torus.Pencil.Arbor.Depth.Landing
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
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

-- Adapted from TorusFiveArborBranchRayPureSlot with one visible direction.
theorem agree_main (D:Shape z i U₀ V E₀) (G:Port z f A B)
    (S:Solid 3 2 (f ∘ put i) A) (N:U₀≠V) (K:o≠E₀ h):
    (3:ℤ)^5∣z (pos i h o)-z (main i E₀):=by
  apply one_duet G S D N D.major
  rw [D.value,ite_eq_right K]

theorem one_hop (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (W:U₀-V=(q:F)*(h-e)):
    fits 3 2 2 q ((pos i h 0:ℤ)-lone i E₀ e) (z (main i E₀)-z (lone i E₀ e)):=by
  obtain ⟨u,T,K⟩:=tint_diff (p:=3) (m:=3)
    (one_pre G (pos_lt i e (E₀ e)) (S _ (put_lt e (E₀ e).val_lt))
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


-- Adapted from TorusFiveArborBranchRayPureShadow with one visible direction.
theorem one_unique_points (G:Port z f A B) (X:x<27) (Y:y<27) (W:w<27)
    (Q:(q:F)≠0) (N:x≠w) (L:y≠w)
    (P:fits 3 3 2 q ((x:ℤ)-w) (z x-z w)) (T:fits 3 3 2 q ((y:ℤ)-w) (z y-z w)):x=y:=by
  have K:=Torus.Pencil.unique (d:=2) G.good.free W Q
  rw [←card_filter] at K
  apply card_le_one.mp K
  · exact mem_filter.mpr ⟨mem_range.mpr X,N.symm,P⟩
  exact mem_filter.mpr ⟨mem_range.mpr Y,L.symm,T⟩

theorem one_virtual (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (Q:(q:F)≠0) (W:U₀-V=(q:F)*(h-e))
    (P:fits 3 3 2 q ((lone i E₀ e:ℤ)-put l x) (z (lone i E₀ e)-z (put l x))):
    fits 3 3 2 q ((lone i E₀ h:ℤ)-lone i E₀ e) (z (main i E₀)-z (lone i E₀ e)):=by
  obtain ⟨k,K⟩:=liftSlot Q (one_hop G S D W)
  rw [show (pos i h 0:ℤ)-lone i E₀ e+3^2*k.val=(pos i h k:ℤ)-lone i E₀ e by
      simp only [pos_add,show (0:F).val=0 by decide,Nat.cast_zero];ring] at K
  by_cases L:k=E₀ h
  · subst k;exact K
  have Y:fits 3 3 2 q ((pos i h k:ℤ)-lone i E₀ e) (z (pos i h k)-z (lone i E₀ e)):=by
    apply Int.ModEq.trans _ K
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    rw [←neg_sub]
    exact dvd_neg.mpr (agree_main D G S J L)
  have Z (j t:F):pos i j t≠put l x:=by
    intro E
    apply N
    simpa [pos,put_cast] using congrArg (fun y:ℕ=>(y:F)) E.symm
  have E:=one_unique_points G (pos_lt i h k) (pos_lt i e (E₀ e)) (put_lt (a:=2) l X) Q
    (Z h k) (Z e (E₀ e)) (joined P Y) P
  obtain ⟨rfl,rfl⟩:=(pos_eq _ _ _ _ _).mp E
  exact (L rfl).elim


-- Adapted from TorusFiveArborBranchRayPureMotion with one visible direction.
theorem one_echo (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0) (W:A-B=r*(i-l))
    (o h:F) (F₁:U₀-V=r*(h-o)):
    ∃q:ℕ,(q:F)=r ∧ Echo z i E₀ (put l x) o h q:=by
  have K:=put_lt (a:=1) o (E₀ o).val_lt
  obtain ⟨L,P⟩:=aim G.tint (I:=i) (L:=l) K X (S _ K) C W N
  obtain ⟨q,_,Q,T⟩:=Sector.extend L P (by decide:0<3)
  exact ⟨q,Q,T,one_virtual G S D J N X (by rw [Q];exact R) (by rw [Q];exact F₁) T⟩


-- Adapted from TorusFiveArborBranchRayPureCluster with one visible direction.
theorem one_internal (G:Port z f A B)
    (Q:(q:F)=r) (P:fits 3 2 2 q ((put l y:ℤ)-put l x) (z (put l y)-z (put l x))):
    matchAt 3 2 0 r ((y:ℤ)-x) (child z l y-child z l x):=by
  rw [fits,dx,dy G.good.lip,show 2+2=1+2+1 by decide,pow_succ' _ (1+2),
    mul_left_comm ((↑(3:ℕ):ℤ)^2*q) (↑(3:ℕ):ℤ) ((y:ℤ)-x)] at P
  apply one_digit Q
  exact Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) P

theorem one_clustered (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (Y:y<9) (F₁:f (put l y)=B):
    (y:F)=x:=by
  by_contra Z
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.ne) (sub_ne_zero.mpr N.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  let h:=(U₀-V)/r
  have K:h≠0:=div_ne_zero (sub_ne_zero.mpr J) R
  have W:U₀-V=r*(h-0):=by rw [sub_zero,mul_div_cancel₀ _ R]
  obtain ⟨q,Q,T⟩:=one_echo G S D J N X C R E 0 h W
  obtain ⟨t,P,L⟩:=one_echo G S D J N Y F₁ R E 0 h W
  have V₁:=precision K L T
  have V₂:=change_slope (j:=0) (s:=2) (by simp) (trim L.1 (by decide:0+2≤3)) V₁
  have V₃:fits 3 2 2 q ((put l y:ℤ)-put l x) (z (put l y)-z (put l x)):=by
    simpa only [fits,←mul_sub,sub_sub_sub_cancel_left] using
      Int.ModEq.sub (trim T.1 (by decide:2≤3)) V₂
  have H:Exact 3 0 ((y:ℤ)-x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using Z
  have V₄:=point_cost (by decide:0<2) Y H (one_internal G Q V₃)
  have U:=load_any (d:=2) G.good.free (put_lt (a:=2) l X) R
  have B₁:=G.tint.count (i:=l) X C N.symm E
  have B₂:mass 3 2 2 z l x r i≤cross 2 2 r z l x:=
    single_le_sum (f:=mass 3 2 2 z l x r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  rw [full_size S] at B₁
  rw [load_step G.good.lip] at U
  norm_num at U V₄ B₁
  omega

end Torus.Pencil.Arbor.Depth.Landing
