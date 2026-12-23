import TorusFiveArborBranchRayFloodCluster
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flood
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
open Torus.Pencil.Arbor.Depth.Landing (Cover Both affine rep)

-- Generalized from TorusFiveArborLandingTilt for arbitrary heights.
theorem one_balance (D:Shape z i U₀ V E₀) (G:Port n z f A B)
    (S:Solid 3 2 (f ∘ put i) A) (h o:F):
    (81:ℤ)∣z (lone i E₀ h)-z (lone i E₀ o):=
  one_equal_g G (pos_lt i o _) (S _ (put_lt o (E₀ o).val_lt))
    (pos_lt i h _) (S _ (put_lt h (E₀ h).val_lt)) ((D.alone h).trans (D.alone o).symm)

theorem one_bias (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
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
    obtain ⟨q,_,T⟩:=one_echo G S D J N X C R E j k (by rw [P];exact (mul_div_cancel₀ _ R).symm)
    exact T.correction (one_balance D G S j 0)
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



theorem one_strike (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0):
    ∃o h:F,h≠o ∧ matchAt 3 3 1 r ((lone i E₀ h:ℤ)-lone i E₀ o)
      (z (lone i E₀ h)-z (lone i E₀ o)):=by
  by_contra! L
  let g:F→F:=fun j=>tint 3 4 z (lone i E₀ j)
  have P (h o:F) (E:h≠o):g h-g o≠r*(h-o):=by
    intro W
    apply L o h E
    obtain ⟨K,Y⟩:=lone_diff i E₀ h o
    rw [←Y] at W
    exact tint_match (one_balance D G S h o) K W
  have K:∀h o r u v:F,h≠0 → o≠0 → h≠o → r≠0 → u≠r*h → v≠r*o → u-v≠r*(h-o) →
      u+v=0:=by decide +kernel
  apply one_bias G S D J N X C
  intro h o H O T
  have V₁:=K h o r (g h-g 0) (g o-g 0) H O T R (by simpa using P h 0 H)
    (by simpa using P o 0 O) (by rw [sub_sub_sub_cancel_right];exact P h o T)
  obtain ⟨u,F₁,U⟩:=tint_diff (p:=3) (m:=4) (one_balance D G S h 0)
  obtain ⟨v,F₂,V₂⟩:=tint_diff (p:=3) (m:=4) (one_balance D G S o 0)
  have F₃:(3:ℤ)∣u+v:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,U,V₂]
    exact V₁
  rw [F₁,F₂,←mul_add]
  exact mul_dvd_mul_left ((↑(3:ℕ):ℤ)^4) F₃

theorem one_strike_cost (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0):
    ∃v<3^2,tint 3 3 z (put i v)=V ∧ 1≤load 2 3 r (child z i) v:=by
  obtain ⟨o,h,L,W⟩:=one_strike G S D J N X C R
  rw [lone,lone,pos,pos,matchAt,dx,dy G.good.lip,show 1+1+3=0+1+3+1 by decide,
    pow_succ' _ (0+1+3),mul_left_comm ((↑(3:ℕ):ℤ)^3*r.val) (↑(3:ℕ):ℤ)] at W
  have P:Exact 3 0 ((put h (E₀ h).val:ℤ)-put o (E₀ o).val):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [put_cast,eq_comm] using L
  refine ⟨_,put_lt o (E₀ o).val_lt,D.alone o,?_⟩
  exact point_cost (by decide:0<2) (put_lt h (E₀ h).val_lt) P
    (Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) W)



theorem one_bunch_cost (G:Port n z f A B) (X:x<9) (C:f (put i x)=A) (N:h≠i)
    (Q:U₀-tint 3 3 z (put i x)=r*(h-i)):
    (bunch z f A h U₀).card≤cross 2 3 r z i x:=by
  have K:mass 3 2 3 z i x r h≤cross 2 3 r z i x:=
    single_le_sum (f:=mass 3 2 3 z i x r) (fun _ _=>Nat.zero_le _) (mem_univ h)
  apply le_trans _ K
  rw [mass,←card_filter]
  apply card_le_card
  intro w W
  obtain ⟨Y,B₁,L⟩:=mem_filter.mp W
  refine mem_filter.mpr ⟨Y,N,?_⟩
  apply tint_match (one_pre G (put_lt (a:=2) i X) C (put_lt (a:=2) h (mem_range.mp Y)) B₁)
    (by rw [pow_zero,one_mul])
  simpa only [zero_add,L,Int.cast_sub,Int.cast_natCast,put_cast] using Q

-- Generalized from TorusFiveArborLandingBoth for arbitrary heights.
theorem one_small (G:Port n z f A B) (BB:Landing.Both z f A) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (K:h≠i):
    (bunch z f A h U₀).card<6:=by
  let r:=(U₀-V)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr J) (sub_ne_zero.mpr K)
  obtain ⟨v,Y,I,Z⟩:=one_strike_cost G S D J N X C R
  have Q:=one_bunch_cost G Y (i:=i) (S _ Y) K (r:=r) (U₀:=U₀)
    (by rw [I];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr K)).symm)
  have L:=BB.margin r R _ (put_lt i Y) (S _ Y)
  rw [load_step G.good.lip] at L
  norm_num at L
  omega



theorem one_clash (G:Port n z f A B) (BB:Landing.Both z f A)
    (K:6≤(bunch z f A i U₀).card) (L:6≤(bunch z f A h V).card)
    (N:h≠i):U₀=V:=by
  by_contra W
  let r:=(V-U₀)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm W)) (sub_ne_zero.mpr N)
  have E:V-U₀=r*(h-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
  have P:Disjoint (patch z f A i U₀) (patch z f A h V):=by
    apply disjoint_left.mpr
    intro w W₁ W₂
    exact N ((patch_visible W₂).2.2.2.symm.trans (patch_visible W₁).2.2.2)
  rw [←patch_size] at K L
  obtain ⟨x,X⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<6) K)
  obtain ⟨X,C,Q,H⟩:=patch_visible X
  have M:=BB.shield r R _ X C 0 (by decide)
    (patch z f A i U₀ ∪ patch z f A h V) (by
      intro y Y
      rcases mem_union.mp Y with Y|Y <;> exact mem_range.mpr (patch_visible Y).1) (by
      intro y Y
      refine ⟨by simp,?_⟩
      rcases mem_union.mp Y with Y|Y
      · obtain ⟨Y,C₁,Q₁,H₁⟩:=patch_visible Y
        apply tint_match (one_pre G X C Y C₁) (by rw [pow_zero,one_mul])
        simp [Q,Q₁,H,H₁]
      obtain ⟨Y,C₁,Q₁,H₁⟩:=patch_visible Y
      apply tint_match (one_pre G X C Y C₁) (by rw [pow_zero,one_mul])
      simpa only [zero_add,Q,Q₁,H,H₁,Int.cast_sub,Int.cast_natCast] using E)
  rw [card_union_of_disjoint P] at M
  norm_num at M;omega

theorem one_isolated (G:Port n z f A B) (BB:Landing.Both z f A) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (K:h≠i)
    (T:Solid 3 2 (f ∘ put h) A):False:=by
  have M:l≠h:=by
    intro W
    subst h
    exact G.ne ((T x X).symm.trans C)
  obtain ⟨a,b,e,D₁⟩:=one_classify G T M X C
  have Z:=many T D₁
  rw [←one_clash G BB (many S D) Z K] at Z
  exact (one_small G BB S D J N X C K).not_ge Z

end Torus.Pencil.Arbor.Depth.BranchRay.Flood
