import TorusFiveArborBranchRayScaledPrice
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

theorem World.no3 (G:World 2 3 14 4 z f A B)
    (Q:126≤groupSize 3 5 (f ∘ put i) A)
    (K:groupSize 3 5 (f ∘ put i) A<162→Tight 2 2 4 54 (child z i) (f ∘ put i) A):
    False:=by
  have P:=(G.down i).share (by decide) Q K
  obtain ⟨x,X,C,Y⟩:=price (k:=1) (b:=3) (G.down i) Q P (by decide)
  have W:=Reserve.upper (b:=3) (D:=4) G.good rfl (put_lt i X)
  have L:=late_charge (m:=5) G.good.lip (agree_digit G.tint A) (i:=i) X C 3
  have U:=spare_step G.good.lip i 5 3 4 x
  rw [row_sum (i:=i) 5 f A (by decide:(0:F)≠1)] at L
  have R:=(G.split.down (i+1)).count.1
  have R':=(G.split.down (i-1)).count.1
  unfold need at Y W
  norm_num [penalty] at L U Y W R R'
  omega

theorem World.strict3 (G:World 2 3 14 4 z f A B) (i:F):
    groupSize 3 5 (f ∘ put i) A<162:=by
  by_contra! R
  exact G.no3 (i:=i) (by omega) (fun W=>(R.not_gt W).elim)

theorem World.light3 (G:World 2 3 14 4 z f A B) (i:F):
    groupSize 3 5 (f ∘ put i) A≤117:=by
  have M:Tight 2 3 4 162 z f A:=by intro d J W;omega
  have V:¬126≤groupSize 3 5 (f ∘ put i) A:=fun H=>
    G.no3 H (fun _=>M.down G (by decide) G.strict3 i)
  have K:=G.down i
  obtain ⟨a,E⟩:=(Canopy.blocks (k:=2) (t:=2) K.good.lip K.tint A).multiple
  norm_num at E
  omega

theorem fourth729 (H:Feasible 3 6 14 z) (T:Tint 3 6 3 z f)
    (V:Binary 6 f A B) (N:A≠B) (M:Split 2 A 3 f):False:=by
  have G:=world H T V N M
  have :=G.light3 0
  have :=G.swap.light3 0
  have K:=(V.down 0).total N
  norm_num at K
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Scaled
