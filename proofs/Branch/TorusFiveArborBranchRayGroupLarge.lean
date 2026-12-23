import TorusFiveArborBranchRayGroupMargin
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

theorem Band.impossible (G:Band 4 s z f A B)
    (Q:7≤s) (E:s≤groupSize 3 2 ((localf f i l ∘ put h) ∘ put e) A)
    (P:PartialPrefix 3 3 6 (child (localz z i l) h) (localf f i l ∘ put h) A):False:=by
  have K:=(G.cell i l).down h
  have J:=K.down e
  have W:=G.level
  obtain ⟨_,x,X,C,D₁⟩:=J.toNode.full_trio (Q.trans E) (J.upper.trans_lt W)
  have D₂:=price_step K.good.lip P (i:=e) X C 1
  have U:=G.budget (i:=i) (l:=l) (h:=h) (put_lt e X) C
  have D₃:=(K.down (e+1)).lower
  have D₄:=(K.down (e-1)).lower
  rw [row_sum (i:=e) 2 _ A (by decide:(0:F)≠1)] at D₂
  norm_num at U D₁ D₂
  omega

theorem Band.strict (G:Band 4 s z f A B) (Q:7≤s):Ceiling f A (3*s-1):=by
  intro i l h
  have K:=(G.cell i l).down h
  by_contra! L
  have M (e:F):s≤groupSize 3 2 ((localf f i l ∘ put h) ∘ put e) A:=by
    unfold count27 at L
    rw [row_sum (i:=e) 2 _ A (by decide:(0:F)≠1)] at L
    have :=(K.down (e+1)).upper
    have :=(K.down (e-1)).upper
    omega
  apply G.impossible Q (M 0)
  apply K.toNode.merge (by decide)
  · intro e;have :=M e;norm_num;omega
  intro e
  have U:=K.down e
  exact (U.toNode.full_trio (Q.trans (M e)) (U.upper.trans_lt U.level)).1

theorem Band.less (G:Band 4 s z f A B) (Q:7≤s):Cap A (s-1) 4 f:=by
  intro i l h e
  change groupSize 3 2 ((localf f i l ∘ put h) ∘ put e) A≤s-1
  by_contra! L
  have E:s≤groupSize 3 2 ((localf f i l ∘ put h) ∘ put e) A:=by omega
  have K:=(G.cell i l).down h
  have U:=K.down e
  have M:=G.branch_margin (R:=s) (G.strict Q) (by omega) i l h
  have P:=(U.toNode.full_trio (Q.trans E) (U.upper.trans_lt U.level)).1
  exact G.impossible Q E (M.dominate K.good.lip K.tint (by decide) P E (by omega))

theorem Band.six (G:Band 4 s z f A B) (Q:6≤s):Band 4 6 z f A B:=by
  induction s,Q using Nat.le_induction with
  | base=>exact G
  | succ s Q ih=>
    have H:=G.level
    have E:Band 4 s z f A B:=
      ⟨G.toNode,by omega,G.less (by omega),G.swap.less (by omega)⟩
    exact ih E
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
