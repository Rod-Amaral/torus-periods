import TorusFiveArborLandingQuiet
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

-- Adapted from TorusFiveArborBranchRayPureReject with one visible direction.
theorem one_majority (G:Port z f A B) (VB:Binary 3 f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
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

theorem binary_reject (G:Port z f A B) (BB:Both z f A) (VB:Binary 3 f A B)
    (S:Solid 3 2 (f ∘ put i) A) (N:l≠i) (X:x<9) (C:f (put l x)=B):False:=by
  obtain ⟨a,b,e,D⟩:=one_classify G S N X C
  have J:=one_unequal G S N X C D
  obtain ⟨h,H,L⟩:=(show ∀u v:F,∃h:F,h≠u ∧ h≠v by decide) i l
  have Q:Beyond 3 2 f l A:=by
    by_contra K
    unfold Beyond at K
    push Not at K
    exact one_isolated G BB S D J N X C H (fun y Y=>K h L y Y)
  exact (one_small G BB S D J N X C N).not_ge (one_majority G VB S D J N X C BB.out Q)

end Torus.Pencil.Arbor.Depth.Landing
