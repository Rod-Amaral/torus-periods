import TorusFiveArborBranchRayFloeRoof
namespace Torus.Pencil.Arbor.Depth.BranchRay.Floe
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


theorem Copse.line (G:Copse 0 z f A B C):
    46≤3*groupSize 3 3 f B+groupSize 3 3 f A:=by
  have P:10≤groupSize 3 3 f B:=G.swap.range.1
  have U:10≤groupSize 3 3 f A:=G.range.1
  by_contra! R
  obtain ⟨_,M,D⟩:=G.ledger
  have :=twelve G.openTips G.good G.color G.ne G.left G.right M D (by omega) (by omega)
  omega

theorem Copse.lower (G:Copse 3 z f A B C) (i l:F):33≤weight 4 f B i l:=by
  have X:=(G.down i).down l
  have P:=G.roof i l
  have :=(X.down 0).line
  have :=(X.down 1).line
  have :=(X.down 2).line
  unfold weight at P ⊢
  rw [sizes,sum3] at P ⊢
  omega

theorem Copse.minor (G:Copse 3 z f A B C) (i l:F):3≤weight 4 f C i l:=by
  have P:=G.roof i l
  have U:=G.swap.roof i l
  have :=sum3labels ((f ∘ put i) ∘ put l) 4 G.ne G.left G.right
  unfold weight at *
  norm_num only [Nat.reducePow] at this
  omega

theorem Copse.outer (G:Copse 3 z f A B C) (o:F):99≤matrix f 5 o B:=by
  have :=G.lower o 0;have :=G.lower o 1;have :=G.lower o 2
  unfold matrix
  rw [sizes,sum3]
  unfold weight at *
  omega

theorem Copse.margin (G:Copse 3 z f A B C) (i l:F):
    Margin 3 16 (localz z i l) (localf f i l) A:=by
  intro d U V r R x X E
  have H:Feasible 3 6 14 z:=G.good
  have T:Tint 3 6 5 z f:=G.color
  unfold localz
  rcases (show d=4 ∨ d=5 by omega) with rfl|rfl
  · have L:=Peak.limit (H.restrict i) (T.down H.lip i) R (i:=l) X E
    have B₁ (o:F):33≤matrix (f ∘ put i) 4 o B:=G.lower i o
    have C₁ (o:F):3≤matrix (f ∘ put i) 4 o C:=G.minor i o
    have K:=pair_rays G.ne G.left G.right R B₁ C₁ l
    norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
    omega
  have L:=Peak.limit H T R (i:=i) (put_lt l X) E
  rw [load_step (Lip.sub H.lip i)] at L
  have B₁ (o:F):99≤matrix f 5 o B:=G.outer o
  have C₁ (o:F):9≤matrix f 5 o C:=by
    have :=G.minor o 0;have :=G.minor o 1;have :=G.minor o 2
    unfold matrix
    rw [sizes,sum3]
    unfold weight at *
    omega
  have K:=pair_rays G.ne G.left G.right R B₁ C₁ i
  norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
  omega


end Torus.Pencil.Arbor.Depth.BranchRay.Floe
