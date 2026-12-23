import TorusFiveArborBranchRayIceRow
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ice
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe

theorem Two.margin (G:Two 5 z f A B C) (i l:F):
    Margin 3 18 (localz z i l) (localf f i l) A:=by
  intro d U V r R x X E
  have H:Feasible 3 6 14 z:=G.good
  have T:Tint 3 6 5 z f:=G.color
  unfold localz
  rcases (show d=4 ∨ d=5 by omega) with rfl|rfl
  · have L:=Peak.limit (H.restrict i) (T.down H.lip i) R (i:=l) X E
    have B₁ (o:F):28≤matrix (f ∘ put i) 4 o B:=(G.cell i o).swap.large (by decide)
    have C₁ (o:F):0≤matrix (f ∘ put i) 4 o C:=Nat.zero_le _
    have K:=pair_rays G.ne G.left G.right R B₁ C₁ l
    norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
    omega
  have L:=Peak.limit H T R (i:=i) (put_lt l X) E
  rw [load_step (Lip.sub H.lip i)] at L
  have B₁ (o:F):82≤matrix f 5 o B:=(G.row o).swap.large (by decide)
  have C₁ (o:F):0≤matrix f 5 o C:=Nat.zero_le _
  have K:=pair_rays G.ne G.left G.right R B₁ C₁ i
  norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
  omega


theorem Two.eighteen (G:Two 3 z f A B C) (X:groupSize 3 3 (f ∘ put h) A=18)
    (V:Margin 3 18 z f A):
    36≤groupSize 3 4 f A ∧ Spire.Pressure 4 6 117 z f A:=by
  obtain ⟨L,R⟩:=Fern.board.rows G.good G.color G.openTips
  have P:=measure R G.good G.color G.ne G.left G.right (G.votes R).1 (h:=h) X
  have D:=price_uniform (G.good.restrict h) (G.openTips.down h) (G.color.down G.good.lip h)
    (G.veil.down G.openTips G.good G.color h) (subfit G.good.lip G.fit h) X (by decide)
  rw [show Torus.PrimeBudget.cost 3 (2+1) (2*3^2-1)=33 by decide] at D
  have W:=V.dominate G.good.lip G.color (by decide) D.agree X.ge (by decide)
  obtain ⟨x,Y,K,J⟩:=D.high
  have M:=Groups.price_step G.good.lip W (i:=h) Y K 1
  refine ⟨P,W,_,put_lt h Y,K,?_⟩
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at P M J
  omega

theorem Two.no_peak (G:Two 5 z f A B C) (i l h:F):
    count27 f A i l h<18:=by
  by_contra! R
  have W:=G.cell i l
  have U:groupSize 3 3 (localf f i l ∘ put h) A=18:=
    le_antisymm ((W.openTips.down h).bound A) R
  obtain ⟨K,L⟩:=W.eighteen U (G.margin i l)
  have D (o:F):28≤groupSize 3 4 ((f ∘ put i) ∘ put o) A:=(G.cell i o).large (by decide)
  have E:groupSize 3 4 ((f ∘ put i) ∘ put l) A+56≤groupSize 3 5 (f ∘ put i) A:=by
    rw [row_sum (i:=l) 4 (f ∘ put i) A zero_ne_one]
    have :=D (l+1)
    have :=D (l-1)
    omega
  unfold localf at K L
  have Y:=Spire.climb (K₀:=407) (G.layer i) L rfl (by omega) D (by norm_num;omega)
    (.inl (by norm_num;omega)) (by decide) (by norm_num;omega)
  have :=Spire.upper (plant G.good G.color) (by decide) Y
    (N₀:=82) (fun u=>(G.row u).large (by decide))
  norm_num at this

end Torus.Pencil.Arbor.Depth.BranchRay.Ice
