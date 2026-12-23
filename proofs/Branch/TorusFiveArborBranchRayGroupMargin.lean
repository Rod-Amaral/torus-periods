import TorusFiveArborBranchRayGroupUpper
namespace Torus.Pencil.Arbor.Depth.BranchRay.Groups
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

theorem Band.row_margin (G:Band 4 s z f A B)
    (V:∀i l:F,weight 4 f A i l<3*q) (i:F):
    Margin 4 (3*q) (child z i) (f ∘ put i) A:=by
  have M:Margin 5 (3*(3*q)) z f A:=by intro d J W;omega
  apply G.toNode.tight M le_rfl _ i
  intro l
  rw [sizes,sum3]
  have :=V l 0
  have :=V l 1
  have :=V l 2
  unfold weight at *
  omega

theorem Band.cell_margin (G:Band 4 s z f A B)
    (V:∀i l:F,weight 4 f A i l<3*q) (i l:F):
    Margin 3 q (localz z i l) (localf f i l) A:=
  (G.down i).toNode.tight (G.row_margin V i) le_rfl (V i) l

theorem Band.branch_margin (G:Band 4 s z f A B) (K:Ceiling f A q)
    (Q:q<3*R) (i l h:F):
    Margin 2 R (child (localz z i l) h) (localf f i l ∘ put h) A:=by
  have V:∀i l:F,weight 4 f A i l<3*(3*R):=by
    intro i l
    have :=K.upper i l
    omega
  apply (G.cell i l).toNode.tight (G.cell_margin V i l) le_rfl _ h
  exact fun e=>(K i l e).trans_lt Q

theorem cost_down (L:Lip 3 z) (i:F) (m x:ℕ):
    3*need m 1 6 (child z i) x≤need (m+1) 1 6 z (put i x):=by
  have :=late_ge L i m x 1 6
  have :=spare_step L i m 1 6 x
  unfold need
  omega

theorem Band.budget (G:Band 4 s z f A B)
    (X:x<3^3) (C:(localf f i l ∘ put h) x=A):
    need 3 1 6 (child (localz z i l) h) x≤27+2*s:=by
  have Y:=put_lt h X
  have Z:=put_lt l Y
  have W:=Reserve.upper (b:=1) (D:=6) G.good rfl (put_lt i Z)
  have D₁:=price_step G.good.lip (agree_digit G.tint A) (i:=i) Z C 1
  rw [row_sum (i:=i) 5 f A (by decide:(0:F)≠1)] at D₁
  have F₁:=cost_down (Lip.sub G.good.lip i) l 4 (put h x)
  have F₂:=cost_down (G.cell i l).good.lip h 3 x
  have K₁:=(G.right.down (i+1)).lower (G.binary.down (i+1)) G.ne
  have K₂:=(G.right.down (i-1)).lower (G.binary.down (i-1)) G.ne
  unfold localz at *
  norm_num at W D₁ F₁ F₂ K₁ K₂
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
