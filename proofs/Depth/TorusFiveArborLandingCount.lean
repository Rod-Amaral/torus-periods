import TorusFiveArborLandingReject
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

theorem at_most_three (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A) (N:l≠i) (P:A≠C₀):
    groupSize 3 2 (f ∘ put l) C₀≤3:=by
  by_cases L:0<groupSize 3 2 (f ∘ put l) C₀
  · obtain ⟨x,X⟩:=card_pos.mp L
    obtain ⟨X,T⟩:=mem_filter.mp X
    have H:=G.change P
    have Y:=mem_range.mp X
    obtain ⟨a,b,e,D⟩:=one_classify H S N Y T
    have J:=one_unequal H S N Y T D
    apply le_trans (b:=((range 3).image (put (x:F))).card) _ (card_image_le.trans (card_range _).le)
    apply card_le_card
    intro w W
    obtain ⟨W,V⟩:=mem_filter.mp W
    obtain ⟨h,u,U,rfl⟩:=breakdown (mem_range.mp W)
    have E:=one_clustered H S D J N Y T (put_lt h U) V
    rw [put_cast] at E
    rw [←E]
    exact mem_image.mpr ⟨u,mem_range.mpr U,rfl⟩
  omega

theorem twentyone (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A):21≤groupSize 3 3 f A:=by
  have K (l:F) (N:l≠i):=And.intro
    (at_most_three G S N (C₀:=A+1) (by simp))
    (at_most_three G S N (C₀:=A-1) ((show ∀a:F,a≠a-1 by decide) A))
  have U:=Caravan.crossing G.good G.tint S (by decide:(1:F)≠0)
  have V:=Caravan.crossing G.good G.tint S (by decide:(-(1:F))≠0)
  rw [←sub_eq_add_neg,sub_neg_eq_add] at V
  have X:=K (i+1) (by simp)
  have Y:=K (i-1) ((show ∀a:F,a-1≠a by decide) i)
  have P:=Caravan.shifted (f ∘ put (i+1)) 2 A
  have Q:=Caravan.shifted (f ∘ put (i-1)) 2 A
  have Z:=full_size S
  rw [row_sum (i:=i) 2 f A zero_ne_one]
  unfold Matrix.matrix at U V
  norm_num only [Nat.reducePow] at P Q Z
  omega

end Torus.Pencil.Arbor.Depth.Landing
