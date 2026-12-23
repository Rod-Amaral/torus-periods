import TorusFiveArborBranchRayPureBunch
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

def patch (z:ℕ→ℤ) (f:ℕ→F) (A i U:F):Finset ℕ:=(bunch z f A i U).image (put i)

theorem patch_size (z:ℕ→ℤ) (f:ℕ→F) (A i U:F):
    (patch z f A i U).card=(bunch z f A i U).card:=card_image_of_injective _ (put_injective i)

theorem patch_visible (Y:y∈patch z f A i U₀):
    y<3^3 ∧ f y=A ∧ tint 3 3 z y=U₀ ∧ (y:F)=i:=by
  obtain ⟨u,T,rfl⟩:=mem_image.mp Y
  obtain ⟨L,P,Q⟩:=mem_filter.mp T
  exact ⟨put_lt i (mem_range.mp L),P,Q,put_cast _ _⟩

theorem clash (G:Node 2 z f A B)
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
  have M:=G.shield 3 (by decide) (by decide) r R _ X C 0 (by decide)
    (patch z f A i U₀ ∪ patch z f A h V) (by
      intro y Y
      rcases mem_union.mp Y with Y|Y <;> exact mem_range.mpr (patch_visible Y).1) (by
      intro y Y
      refine ⟨by simp,?_⟩
      rcases mem_union.mp Y with Y|Y
      · obtain ⟨Y,C₁,Q₁,H₁⟩:=patch_visible Y
        apply tint_match (pre G X C Y C₁) (by rw [pow_zero,one_mul])
        simp [Q,Q₁,H,H₁]
      obtain ⟨Y,C₁,Q₁,H₁⟩:=patch_visible Y
      apply tint_match (pre G X C Y C₁) (by rw [pow_zero,one_mul])
      simpa only [zero_add,Q,Q₁,H,H₁,Int.cast_sub,Int.cast_natCast] using E)
  rw [card_union_of_disjoint P] at M
  norm_num at M;omega

theorem isolated (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
    (J:U₀≠V) (N:l≠i) (X:x<9) (C:f (put l x)=B) (K:h≠i):∃y<9,f (put h y)=B:=by
  by_contra! L
  have T:Solid 3 2 (f ∘ put h) A:=fun y Y=>
    (G.binary _ (put_lt h Y)).resolve_right (L y Y)
  have M:l≠h:=by
    intro W
    subst h
    exact G.ne ((T x X).symm.trans C)
  obtain ⟨a,b,e,D₁⟩:=classify G T M X C
  have Z:=many T D₁
  rw [←clash G (many S D) Z K] at Z
  exact (small G S D J N X C K).not_ge Z
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
