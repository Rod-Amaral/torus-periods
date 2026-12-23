import TorusFiveArborBranchRayFloodBias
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

-- Generalized from TorusFiveArborLandingQuiet for arbitrary heights.
theorem one_quiet_trio (G:Port n z f A B)
    (Q:Beyond 3 2 f l A) (N:Beyond 3 1 (f ∘ put l) h A)
    (S:Solid 3 1 ((f ∘ put l) ∘ put h) A):Silent 3 0 3 (child (child z l) h):=by
  have H:=G.good.restrict l
  have T:=G.tint.down G.good.lip l
  have L:=H.restrict h
  have U:=T.down H.lip h
  have P:Prefix 3 1 1 (child (child z l) h):=
    fun x X y Y=>(U.diff X Y).mp ((S _ X).trans (S _ Y).symm)
  have W:=quiet_prefix L.lip P
  have K:OpenLevels 3 2 2 3 z f A:=fun _ U V=>by omega
  have O:=(K.step G.good G.tint Q).step H T N
  apply spareChain L
  intro d K
  by_cases J:d=0
  · subst d
    refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [W _ X 1 (mem_units.mpr one_ne_zero)]
    decide
  exact (O _ (by omega) K).fill S

theorem one_frozen_trio (G:Port n z f A B)
    (Q:Beyond 3 2 f l A) (N:Beyond 3 1 (f ∘ put l) h A)
    (S:Solid 3 1 ((f ∘ put l) ∘ put h) A) (o e:F):
    (3:ℤ)^5∣z (pos l h o)-z (pos l h e):=by
  have H:=(G.good.restrict l).restrict h
  have W:=(one_quiet_trio G Q N S).decide_more (by decide) H 0 e.val e.val_lt o.val o.val_lt (by simp)
  rw [pos,pos,dy G.good.lip,dy (Lip.sub G.good.lip l)]
  norm_num at W ⊢
  omega

theorem one_finished (G:Port n z f A B)
    (Q:Beyond 3 2 f l A) (N:Beyond 3 1 (f ∘ put l) h A)
    (S:Solid 3 1 ((f ∘ put l) ∘ put h) A) (o:F):
    Complete 1 3 z (pos l h o):=by
  refine ⟨univ.image (pos l h),?_,?_,?_⟩
  · intro y Y
    obtain ⟨k,_,rfl⟩:=mem_image.mp Y
    exact mem_range.mpr (pos_lt _ _ _)
  · have K:Function.Injective (pos l h):=fun _ _ H=>((pos_eq _ _ _ _ _).mp H).2
    rw [card_image_of_injective _ K,card_univ,ZMod.card]
    decide
  intro y Y
  obtain ⟨k,_,rfl⟩:=mem_image.mp Y
  exact ⟨(pos_iff _ _ _ _ _).mpr rfl,one_frozen_trio G Q N S k o⟩



theorem one_entry (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (X:x<27) (C:f x=A) (I:(x:F)=l) (P:U₀-tint 3 3 z x=(q:F)*(i-l)):
    fits 3 1 3 q ((i.val:ℤ)-x) (z (main i E₀)-z x):=by
  obtain ⟨u,T,K⟩:=tint_diff (p:=3) (m:=3)
    (one_pre G X C (pos_lt i 0 (E₀ 0+1)) (S _ (put_lt 0 (E₀ 0+1).val_lt)))
  have J:u≡q*((i.val:ℤ)-x) [ZMOD (↑(3:ℕ):ℤ)]:=by
    rw [←ZMod.intCast_eq_intCast_iff]
    change (u:F)=tint 3 3 z (main i E₀)-tint 3 3 z x at K
    rw [K,D.major,P]
    simp [I]
  change z (main i E₀)-z x=↑(3:ℕ)^3*u at T
  rw [fits,T,show 1+3=3+1 by decide,pow_succ,mul_assoc]
  exact J.mul_left'

theorem one_aim_at (D:Shape z i U₀ V E₀) (G:Port n z f A B)
    (S:Solid 3 2 (f ∘ put i) A) (J:U₀≠V) (K:o≠E₀ e)
    (T:fits 3 2 3 q ((i.val:ℤ)-x+3^1*e.val) (z (main i E₀)-z x)):
    fits 3 2 3 q ((pos i e o:ℤ)-x) (z (pos i e o)-z x):=by
  have K₁:Int.ModEq 243 (z (pos i e o)-z x) (z (main i E₀)-z x):=by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_right]
    exact agree_main D G S J K
  apply K₁.trans
  apply Int.ModEq.trans T
  rw [Int.modEq_iff_dvd,←mul_sub,pos_add,
    show i.val+3*(e.val+3*(o.val:ℤ))-x-(i.val-x+3^1*(e.val:ℤ))=3^2*o.val by ring,
    mul_assoc,mul_left_comm (q:ℤ),←mul_assoc]
  exact dvd_mul_right _ _

theorem one_forced (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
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
  obtain ⟨e,W⟩:=liftSlot (by rw [Q];exact R:(q:F)≠0) (one_entry G S D X C I P)
  have E:¬(3:ℤ)∣(pos i e (E₀ e+1):ℤ)-x:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [pos,put_cast,I] using N
  exact T.avoid (pos_lt i e _) E B₁ (one_aim_at D G S J (by simp) W)

-- Generalized from TorusFiveArborLandingReject for arbitrary heights.
theorem one_majority (G:Port n z f A B) (VB:Binary 3 f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (O:Out z f A) (Q:Beyond 3 2 f l A):
    6≤(bunch z f A l U₀).card:=by
  obtain ⟨e,u,X₁,rfl⟩:=breakdown (show x<3^2 from X)
  have D₁ (h:F) (L:h≠e):Solid 3 1 ((f ∘ put l) ∘ put h) A:=by
    intro w W
    apply (VB _ (put_lt l (put_lt h W))).resolve_right
    intro Y
    have :=one_clustered G S D J N X C (put_lt (a:=1) h W) Y
    rw [put_cast,put_cast] at this
    exact L this
  have K (h:F) (L:h≠e) (o:F):put h o.val∈bunch z f A l U₀:=by
    have U:Beyond 3 1 (f ∘ put l) h A:=
      ⟨e,L.symm,u,X₁,fun W=>G.ne (W.symm.trans C)⟩
    have B₁:=D₁ h L
    have W:=B₁ o.val o.val_lt
    refine mem_filter.mpr ⟨mem_range.mpr (put_lt (a:=1) h o.val_lt),W,?_⟩
    exact one_forced G S D J O N (pos_lt l h o) W (put_cast _ _) (one_finished G Q U B₁ o)
  let F₁:F→Finset ℕ:=fun h=>(range 3).image (put h)
  have U (h:F) (L:h≠e):F₁ h⊆bunch z f A l U₀:=by
    intro v V₁
    obtain ⟨w,W,rfl⟩:=mem_image.mp V₁
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp W)] using K h L (w:F)
  have P:Disjoint (F₁ (e+1)) (F₁ (e-1)):=by
    apply disjoint_left.mpr
    intro w W Y
    obtain ⟨v,_,rfl⟩:=mem_image.mp W
    obtain ⟨t,_,E⟩:=mem_image.mp Y
    have E₁:=congrArg (fun y:ℕ=>(y:F)) E
    simp only [put_cast] at E₁
    exact (show ∀j:F,j-1≠j+1 by decide) e E₁
  have V₁:=card_le_card (union_subset (U (e+1) (by simp)) (U (e-1) (by simp)))
  rw [card_union_of_disjoint P,show (F₁ (e+1)).card=3 from
    (card_image_of_injective _ (put_injective _)).trans (card_range _),
    show (F₁ (e-1)).card=3 from (card_image_of_injective _ (put_injective _)).trans (card_range _)] at V₁
  exact V₁

end Torus.Pencil.Arbor.Depth.BranchRay.Flood
