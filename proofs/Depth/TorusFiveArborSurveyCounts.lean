import TorusFiveArborSheafColours
import TorusFiveArborBranchRayZebraClosed
namespace Torus.Pencil.Arbor.Depth.Survey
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
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal

theorem slice729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (C:3^(k-1)≤Reciprocal.coverage 3 k (painted 5 l f B)) (L:2≤k) (J:k≤5)
    (h o:F) (Y:Tint 3 4 4 (child (child z i) h) g) (u:F):
    3^(k+1-3)∣groupSize 3 3 (g ∘ put o) u:=by
  have P:=facing T S I K
  have E:Block 3 3 3 (put i ∘ put h ∘ put o ∘ id) z (child (child (child z i) h) o):=
    (((Block.same _ _ _).prepend ((H.restrict i).restrict h).lip).prepend (H.restrict i).lip).prepend H.lip
  refine colours H.free P R (by omega) J C E rfl ?_ (same_row _ _) (by decide)
    (by omega) (Y.down ((H.restrict i).restrict h).lip o) (by decide) u
  intro x X
  exact row_mem.mpr ⟨E.bound _ X,put_cast _ _⟩

theorem popular (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (h o:F) (Y:Tint 3 4 4 (child (child z i) h) g):
    ∃u:F,12≤groupSize 3 3 (g ∘ put o) u ∧ groupSize 3 3 (g ∘ put o) u≤14:=by
  have G:=Summit.basin ((H.restrict i).restrict h) (Flow.level729 H (prefix_tint T) i h) Y o
  have D:=Zebra.minimum G
  obtain ⟨u,Q⟩:=getHigh (matrix (g ∘ put o) 2)
  rw [Q,←matrix_sum] at D
  exact ⟨u,D⟩

theorem next_tint (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (h:F):
    ∃g:ℕ→F,Tint 3 4 4 (child (child z i) h) g:=by
  have W:Solid 3 4 ((f ∘ put i) ∘ put h) A:=fun x X=>S _ (put_lt _ X)
  exact (Cleft.inside (H.restrict i).lip (T.down H.lip i) W).tint

theorem miss729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (N:B≠A):
    Reciprocal.coverage 3 4 (painted 5 l f B)<27:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  obtain ⟨g,Y⟩:=next_tint H T S 0
  obtain ⟨u,U,V⟩:=popular H T 0 0 Y
  by_contra! C
  have D:9∣groupSize 3 3 (g ∘ put 0) u:=
    slice729 H T S I K R (k:=4) C (by decide) (by decide) 0 0 Y u
  omega

end Torus.Pencil.Arbor.Depth.Survey
