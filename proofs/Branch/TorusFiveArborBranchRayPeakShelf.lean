import TorusFiveArborBranchRayPeakBill
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


structure Shelf (z:ℕ→ℤ) (g:ℕ→F):Prop where
  good:Feasible 3 4 12 z
  color:Tint 3 4 4 z g
  budget:Flow.Budget 3 3 3 4 5 z
  vary:∀u:F,¬Solid 3 4 g u
  edge:∀r:F,r≠0 → ∀x<3^4,load 4 4 r z x<27
  flat:∀i l u:F,matrix g 3 i u=matrix g 3 l u

theorem Shelf.basin (G:Shelf z g) (i:F):Basin (child z i) (g ∘ put i):=by
  refine ⟨G.good.restrict _,G.color.down G.good.lip _,?_⟩
  intro y Y
  let c:ℕ→F:=fun _=>0
  have H:Solid 3 4 c 0:=fun _ _=>rfl
  have J:Solid 3 3 (c ∘ put i) 0:=fun _ _=>rfl
  have P:PartialPrefix 3 4 4 z c 0:=fun u U _ v V _=>prefix_tint G.color u U v V
  have K:=price_step G.good.lip P (i:=i) Y rfl 3
  have W:=G.budget.three (put_lt i Y)
  rw [full_size H,full_size J] at K
  norm_num at K W;omega

theorem Shelf.mixed (G:Shelf z g) (i:F):Mixed (g ∘ put i):=by
  intro u S
  have R:Room 3 3 4 z:=⟨1,one_ne_zero,G.edge _ one_ne_zero⟩
  exact G.vary u (one_color G.good G.color R S)

theorem Shelf.sum (G:Shelf z g) (i u:F):
    groupSize 3 4 g u=3*matrix g 3 i u:=by
  rw [matrix_sum g 3,sumcol,G.flat 0 i,G.flat 1 i,G.flat 2 i]
  omega

theorem Shelf.beam (G:Shelf z g) (i u:F) (R:r≠0):
    matrix g 3 i u+Matrix.rays (matrix g 3) i u r=27:=by
  unfold Matrix.rays
  rw [G.flat (i+1) i,G.flat (i-1) i,←add_assoc]
  exact three_labels (g ∘ put i) 3 u R

theorem Shelf.below (G:Shelf z g) (i u:F):Below (child z i) (g ∘ put i) u:=by
  intro r R x X C
  have K:=G.beam i u R
  have L:=G.edge r R _ (put_lt i X)
  have D:=cross_two G.color (i:=i) X C r
  rw [load_step G.good.lip] at L
  unfold Matrix.rays matrix at K
  omega

theorem Shelf.toll (G:Shelf z g) (R:r≠0) (X:x<3^4) (K:0<matrix g 3 i A):
    27≤matrix g 3 i A+Flow.toll 3 4 z x 4 r:=by
  obtain ⟨y,Y,U⟩:=hit G.good.lip G.color K r
  have W:=toll_ge Y (prefix_tint G.color x X y Y) r
  exact (G.beam i A R).ge.trans (Nat.add_le_add_left (U.trans W) _)

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
