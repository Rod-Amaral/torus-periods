import TorusFiveArborLandingTilt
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

-- Adapted from TorusFiveArborBranchRayPureBunch with one visible direction.
theorem one_small (G:Port z f A B) (BB:Both z f A) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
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


-- Adapted from TorusFiveArborBranchRayPureIsolate with one visible direction.
theorem one_clash (G:Port z f A B) (BB:Both z f A)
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

theorem one_isolated (G:Port z f A B) (BB:Both z f A) (S:Solid 3 2 (f ∘ put i) A) (D:Shape z i U₀ V E₀)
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

end Torus.Pencil.Arbor.Depth.Landing
