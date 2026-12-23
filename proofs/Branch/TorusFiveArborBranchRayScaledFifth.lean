import TorusFiveArborBranchRayScaledExtra
namespace Torus.Pencil.Arbor.Depth.BranchRay.Scaled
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

theorem World.strict4 (G:World 1 4 14 5 z f A B) (i l:F):
    weight 4 f A i l<54:=by
  by_contra! R
  exact G.no4 (i:=i) (l:=l) (by omega) (fun W=>(R.not_gt W).elim)

theorem World.row4 (G:World 1 4 14 5 z f A B) (i:F):
    groupSize 3 5 (f ∘ put i) A<162:=by
  have H (l:F):groupSize 3 4 (localf f i l) A<54:=G.strict4 i l
  have :=H 0
  have :=H 1
  have :=H 2
  unfold localf at *
  rw [sizes,sum3]
  omega

theorem World.light4 (G:World 1 4 14 5 z f A B) (i l:F):
    weight 4 f A i l≤39:=by
  have M:Tight 1 4 5 162 z f A:=by intro d J W;omega
  have R:=M.down (q:=54) G (by decide) G.row4 i
  have V:¬42≤weight 4 f A i l:=fun H=>
    G.no4 H (fun _=>R.down (G.down i) (by decide) (G.strict4 i) l)
  have K:=(G.down i).down l
  obtain ⟨a,E⟩:=(Canopy.blocks (k:=1) (t:=2) K.good.lip K.tint A).multiple
  norm_num at E
  unfold weight at V ⊢
  omega

theorem fifth729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (V:Binary 6 f A B) (N:A≠B) (M:Split 1 A 4 f):False:=by
  have G:=world H T V N M
  have P:=G.light4 0 0
  have U:=G.swap.light4 0 0
  have K:=((V.down 0).down 0).total N
  norm_num at K
  unfold weight at P U
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
