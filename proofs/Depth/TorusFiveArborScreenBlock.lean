import TorusFiveArborSurveyFloor
import TorusFiveArborBranchRayPrismConclusion
namespace Torus.Pencil.Arbor.Depth.Screen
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
open Torus.Pencil.Arbor.Depth.Survey

structure Panel (z:ℕ→ℤ) (g:ℕ→F):Prop where
  good:Feasible 3 4 12 z
  color:Tint 3 4 4 z g
  budget:Flow.Budget 3 3 3 4 5 z
  row:Rigid 3 3 5 z g
  total:∀u:F,3∣groupSize 3 4 g u

theorem panel (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (C:3≤Reciprocal.coverage 3 2 (painted 5 l f B)) (h:F)
    (Y:Tint 3 4 4 (child (child z i) h) g):Panel (child (child z i) h) g:=by
  have P:=facing T S I K
  have E:Block 3 2 4 (put i ∘ put h ∘ id) z (child (child z i) h):=
    ((Block.same _ _ _).prepend (H.restrict i).lip).prepend H.lip
  have W:= (H.restrict i).restrict h
  have M (x:ℕ) (X:x<3^4):put i (put h x)∈Reciprocal.row 5 i:=
    row_mem.mpr ⟨E.bound _ X,put_cast _ _⟩
  refine ⟨W,Y,Flow.level729 H (prefix_tint T) i h,?_,?_⟩
  · exact rigidity H.free P R (k:=2) (by decide) (by decide) C (h:=3) E rfl M
      (same_row _ _) (by decide) (by decide) W.lip Y (by decide)
  exact colours H.free P R (k:=2) (by decide) (by decide) C E rfl M
      (same_row _ _) (by decide) (by decide) Y (by decide)

theorem Panel.basin (G:Panel z g) (i:F):Basin (child z i) (g ∘ put i):=
  Summit.basin G.good G.budget G.color i

theorem Panel.sum (G:Panel z g) (D:PartialPrefix 3 3 5 (child z i) (g ∘ put i) A):
    3*matrix g 3 i A≤sumcol (matrix g 3) A:=by
  by_cases K:0<matrix g 3 i A
  · rw [←matrix_sum]
    exact (G.row i A D K).1
  omega
theorem Panel.toll (G:Panel z g) (X:x<3^4) (i r:F):
    Zebra.peak (matrix g 3) i r≤Flow.toll 3 4 z x 4 r:=by
  have K (u:F):Zebra.hit (matrix g 3) i u r≤Flow.toll 3 4 z x 4 r:=by
    unfold Zebra.hit;split
    · omega
    obtain ⟨y,Y,U⟩:=Peak.hit G.good.lip G.color (i:=i) (A:=u) (by omega) r
    exact U.trans (toll_ge Y (prefix_tint G.color x X y Y) r)
  exact max_le (K 0) (max_le (K 1) (K 2))

theorem Panel.spent (G:Panel z g) (X:x<3^3) (C:g (put i x)=A):
    let M:=matrix g 3
    Zebra.peak M i 1+Zebra.peak M i 2+sumcol M A+3*need 3 2 5 (child z i) x≤135+M i A:=by
  intro M
  have K₁:=G.toll (put_lt i X) i 1
  have K₂:=G.toll (put_lt i X) i 2
  have J:=G.budget.three (put_lt i X)
  rw [flow_parts] at J
  have D:=price_step G.good.lip (agree_digit G.color A) (i:=i) X C 2
  rw [matrix_sum g 3] at D
  change _ ≤135+groupSize 3 3 (g ∘ put i) A
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at J D
  unfold M
  omega


end Torus.Pencil.Arbor.Depth.Screen
