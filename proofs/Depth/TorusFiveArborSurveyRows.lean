import TorusFiveArborSurveyCounts
import TorusFiveArborSheafForce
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

structure Firm (z:ℕ→ℤ) (g:ℕ→F):Prop where
  good:Feasible 3 4 12 z
  color:Tint 3 4 4 z g
  budget:Flow.Budget 3 3 3 4 5 z
  row:Rigid 3 3 5 z g
  cell:∀i:F,Rigid 3 2 5 (child z i) (g ∘ put i)
  total:∀u:F,9∣groupSize 3 4 g u
  localSize:∀i u:F,3∣matrix g 3 i u

theorem firm (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (C:9≤Reciprocal.coverage 3 3 (painted 5 l f B)) (h:F)
    (Y:Tint 3 4 4 (child (child z i) h) g):Firm (child (child z i) h) g:=by
  have P:=facing T S I K
  have E:Block 3 2 4 (put i ∘ put h ∘ id) z (child (child z i) h):=
    ((Block.same _ _ _).prepend (H.restrict i).lip).prepend H.lip
  have W:= (H.restrict i).restrict h
  have M (x:ℕ) (X:x<3^4):put i (put h x)∈Reciprocal.row 5 i:=
    row_mem.mpr ⟨E.bound _ X,put_cast _ _⟩
  refine ⟨W,Y,Flow.level729 H (prefix_tint T) i h,?_,?_,?_,?_⟩
  · exact rigidity H.free P R (k:=3) (by decide) (by decide) C (h:=3) E rfl M
      (same_row _ _) (by decide) (by decide) W.lip Y (by decide)
  · intro o
    have D:Block 3 3 3 (put i ∘ put h ∘ put o ∘ id) z (child (child (child z i) h) o):=
      (((Block.same _ _ _).prepend W.lip).prepend (H.restrict i).lip).prepend H.lip
    exact rigidity H.free P R (k:=3) (by decide) (by decide) C (h:=2) D rfl
      (fun x X=>M _ (put_lt o X)) (same_row _ _) (by decide) (by decide)
      (W.restrict o).lip (Y.down W.lip o) (by decide)
  · exact colours H.free P R (k:=3) (by decide) (by decide) C E rfl M
      (same_row _ _) (by decide) (by decide) Y (by decide)
  exact fun o=>slice729 H T S I K R (k:=3) C (by decide) (by decide) h o Y

theorem Firm.basin (G:Firm z g) (i:F):Basin (child z i) (g ∘ put i):=
  Summit.basin G.good G.budget G.color i

end Torus.Pencil.Arbor.Depth.Survey
