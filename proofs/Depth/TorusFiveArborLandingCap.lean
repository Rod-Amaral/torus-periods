import TorusFiveArborLandingView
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
open Torus.Pencil.Arbor.Depth.Jetty
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal

theorem unique_color (D:18<groupSize 3 3 f A) (S:Solid 3 2 (f ∘ put l) B):A=B:=by
  by_contra N
  have E:groupSize 3 2 (f ∘ put l) A=0:=by
    by_contra! R
    obtain ⟨x,X⟩:=card_pos.mp (Nat.pos_of_ne_zero R)
    obtain ⟨X,V⟩:=mem_filter.mp X
    exact N (V.symm.trans (S x (mem_range.mp X)))
  have P:=Caravan.shifted (f ∘ put (l+1)) 2 A
  have Q:=Caravan.shifted (f ∘ put (l-1)) 2 A
  rw [row_sum (i:=l) 2 f A zero_ne_one] at D
  norm_num only [Nat.reducePow] at P Q
  omega

theorem limit18 (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f) (Q:busy (matrix f 3) i A):
    matrix f 3 i A≤18:=by
  by_contra! D
  have V:Orchard.Mixed 2 (f ∘ put i):=by
    intro l B S
    have H:=unique_color D S
    subst B
    exact exclude (single_view G W i A) (double_view G Q) S (W i A)
  obtain ⟨l,L,_⟩:=Canopy.fullest 2 (f ∘ put i) A
  have K:=(G.down W i).local_six V l A
  unfold matrix at D K
  norm_num only [Nat.reduceAdd] at L
  omega

theorem whole (f:ℕ→F) (i A:F) (R:r≠0):matrix f 3 i A+matrix f 3 i (A+r)+matrix f 3 i (A-r)=27:=by
  have P:=Caravan.shifted (f ∘ put i) 3 A
  rcases (show ∀r:F,r≠0 → r=1 ∨ r= -1 by decide) r R with rfl|rfl
  · exact P
  rw [←sub_eq_add_neg,sub_neg_eq_add,add_right_comm]
  exact P

theorem exc (W:Orchard.Mixed 3 f) (i A:F) (R:r≠0):
    0<matrix f 3 i (A+r) ∨ 0<matrix f 3 i (A-r):=by
  have H:=whole f i A R
  by_contra! Q
  exact W i A (Groups.enough (show 27≤matrix f 3 i A by omega))

end Torus.Pencil.Arbor.Depth.Landing
