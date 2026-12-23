import TorusFiveArborBranchRayFrostFourth
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


theorem pair_rays (O:A≠B) (J:A≠C) (K:B≠C) (R:r≠0)
    (U:∀l:F,N≤matrix f m l B) (V:∀l:F,M≤matrix f m l C) (i:F):
    N+M≤Matrix.rays (matrix f m) i A r:=by
  have E:(A+r=B ∧ A-r=C) ∨ (A+r=C ∧ A-r=B):=
    (show ∀A B C r:F,A≠B→A≠C→B≠C → r≠0→(A+r=B ∧ A-r=C) ∨ (A+r=C ∧ A-r=B)
      by decide) A B C r O J K R
  unfold Matrix.rays
  rcases E with ⟨Y,Z⟩|⟨Y,Z⟩
  · rw [Y,Z];exact Nat.add_le_add (U _) (V _)
  rw [Y,Z,add_comm]
  exact Nat.add_le_add (V _) (U _)

theorem Grove.margin (G:Grove 3 z f A B C) (i l:F):
    Margin 3 14 (localz z i l) (localf f i l) A:=by
  intro d U V r R x X E
  have H:Feasible 3 6 14 z:=G.good
  have T:Tint 3 6 5 z f:=G.color
  unfold localz
  rcases (show d=4 ∨ d=5 by omega) with rfl|rfl
  · have L:=Peak.limit (H.restrict i) (T.down H.lip i) R (i:=l) X E
    have B₁ (o:F):36≤matrix (f ∘ put i) 4 o B:=((G.down i).down o).swap.range.1
    have C₁ (o:F):4≤matrix (f ∘ put i) 4 o C:=G.fourth729 i o
    have K:=pair_rays G.ne G.left G.right R B₁ C₁ l
    norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
    omega
  have L:=Peak.limit H T R (i:=i) (put_lt l X) E
  rw [load_step (Lip.sub H.lip i)] at L
  have B₁ (o:F):108≤matrix f 5 o B:=(G.down o).swap.range.1
  have C₁ (o:F):12≤matrix f 5 o C:=by
    have :=G.fourth729 o 0;have :=G.fourth729 o 1;have :=G.fourth729 o 2
    unfold matrix
    rw [sizes,sum3]
    unfold weight at *
    omega
  have K:=pair_rays G.ne G.left G.right R B₁ C₁ i
  norm_num only [Nat.reducePow,Nat.reduceAdd] at L K ⊢
  omega

theorem Grove.no_peak (G:Grove 3 z f A B C) (i l h:F):
    count27 f A i l h≤13:=by
  by_contra! L
  have X:=((G.path.down i).down l)
  have W:14≤groupSize 3 3 (localf f i l ∘ put h) A:=L
  have T:=((X.down h).price W).agree
  exact G.no_align (i:=i) (l:=l) (h:=h) W ((G.margin i l).dominate X.good.lip X.color
    (by decide) T W (by decide))

theorem Grove.false (G:Grove 3 z f A B C):False:=by
  obtain ⟨i,l,h,X,P⟩:=Thicket.high729 G.good G.color G.openTips
  have O:X=A ∨ X=B ∨ X=C:=(show ∀A B C X:F,A≠B→A≠C→B≠C→X=A∨X=B∨X=C by decide)
    _ _ _ _ G.ne G.left G.right
  have V:=G.no_peak i l h
  have W:=G.swap.no_peak i l h
  have U:=(((G.down i).down l).down h)
  have J:=U.range.1
  have K:=U.swap.range.1
  have E:=sum3labels (localf f i l ∘ put h) 3 G.ne G.left G.right
  unfold count27 localf at *
  norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at *
  rcases O with rfl|rfl|rfl <;>omega

theorem sixteen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (Q:¬ConstantClass 6 5 f):
    ∃i l h A:F,16≤groupSize 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A:=by
  by_contra! V
  have K:Limited 3 f:=fun i l h A=>Nat.le_of_lt_succ (V i l h A)
  obtain ⟨D,G,_⟩:=model729 H T Q
  obtain ⟨A,B,C,O,J,Z,W,_⟩:=Thicket.select G.scale
  exact Grove.false (z:=z) (f:=f) (A:=A) (B:=B) (C:=C)
    ⟨H,T,Q,K,by decide,O,J,Z,D,G,W⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
