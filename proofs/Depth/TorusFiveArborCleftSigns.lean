import TorusFiveArborCleftSight
namespace Torus.Pencil.Arbor.Depth.Cleft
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
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem line_sum (H:Feasible 3 5 13 z) (T:Tint 3 5 4 z f)
    (S:Solid 3 4 (f ∘ put i) A) (W:Visible 3 4 f i A)
    (C:Tint 3 4 4 (child z i) g) (R:r≠0) (h:F):
    BranchRay.Matrix.diagonal (matrix (g) 3) h r ≤27:=by
  have K:groupSize 3 4 (fun x:ℕ=>g x-r*x) h≤27:=by
    apply image_le H T S W C R (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 3 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    Peak.tilted,Peak.tilted,Peak.tilted,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K


theorem cannot_see (H:Feasible 3 5 13 z) (T:Tint 3 5 4 z f)
    (W:Flow.Budget 3 4 2 5 5 z) (S:Solid 3 4 (f ∘ put i) A):
    ¬Visible 3 4 f i A:=by
  intro V
  have K:=H.restrict i
  have L:=W.down H (prefix_tint T) i
  obtain ⟨g,G⟩:=(inside H.lip T S).tint
  apply Route.fail (z:=child z i) (g:=g)
  refine ⟨K,G,L,?_,fun _ R _ X=>edge H T S V R X,
    constant_rows (fun _ R=>line_sum H T S V G R) (fun j=>col_sum (g ∘ put j) 3)⟩
  intro u P
  exact (Summit.cases K L G 0).1 u fun x X=>P _ (put_lt 0 X)

theorem no_visibility729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put l) A):
    ¬Visible 3 4 (f ∘ put i) l A:=
  cannot_see (H.restrict i) (T.down H.lip i)
    ((Flow.root_budget H (b:=1) (D:=6) rfl).down H (prefix_tint T) i) S

end Torus.Pencil.Arbor.Depth.Cleft
