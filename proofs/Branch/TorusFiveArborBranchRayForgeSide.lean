import TorusFiveArborBranchRayForgeDensity
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forge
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
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest

structure Pair81 (z:ℕ→ℤ) (f:ℕ→F) (i l h A B C:F):Prop where
  grid:Cup 2 4 2 7 z f
  il:i≠l
  ih:i≠h
  lh:l≠h
  ab:A≠B
  ac:A≠C
  bc:B≠C
  core:Solid 3 3 (f ∘ put i) A
  left:0<matrix f 3 l B
  right:0<matrix f 3 h B

theorem Pair81.swap (P:Pair81 z f i l h A B C):Pair81 z f i h l A B C:=
  ⟨P.grid,P.ih,P.il,P.lh.symm,P.ab,P.ac,P.bc,P.core,P.right,P.left⟩

theorem Pair81.data (P:Pair81 z f i l h A B C):
    matrix f 3 l C=0 ∧ 14≤matrix f 3 l A ∧ ¬Solid 3 3 (f ∘ put l) A:=by
  obtain ⟨L,X⟩:=P.grid.single (by decide) P.core P.ih P.ab P.ac P.bc
    P.right P.il P.lh.symm
  norm_num only [Nat.reducePow,Nat.reduceAdd] at L X
  have K:=total f 3 l P.ab P.ac P.bc
  have :=P.left
  exact ⟨L,by omega,fun S=>by have D:matrix f 3 l A=27:=full_size S;omega⟩

theorem Pair81.row (P:Pair81 z f i l h A B C) (o:F):
    matrix (f ∘ put l) 2 o A+matrix (f ∘ put l) 2 o B=9:=by
  obtain ⟨u,v,I,J,K⟩:∃u v:F,o≠u ∧ o≠v ∧ u≠v:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have T:matrix f 3 l C=matrix (f ∘ put l) 2 o C+
      (matrix (f ∘ put l) 2 u C+matrix (f ∘ put l) 2 v C):=sum_total _ _ _ I J K
  have D:=total (f ∘ put l) 2 o P.ab P.ac P.bc
  have :=P.data.1
  omega

theorem Pair81.full (P:Pair81 z f i l h A B C)
    (S:Solid 3 2 ((f ∘ put l) ∘ put o) A) (v:F):
    6≤matrix (f ∘ put l) 2 v A:=by
  by_cases N:o=v
  · subst v;exact le_trans (by decide:6≤9) (full_size S).ge
  obtain ⟨w,K,J⟩:=Torus.Pencil.Trio.other N
  obtain ⟨_,X,V⟩:=P.swap.data
  have M:=leak P.grid P.il P.ih P.lh P.core V P.data.2.2 (by omega) S
  let r:=(B-A)/(v-o)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr P.ab.symm) (sub_ne_zero.mpr (Ne.symm N))
  have H:=P.grid.good.restrict l
  have D:=P.grid.tint.down P.grid.good.lip l
  have T:Prefix 3 2 1 (localz z l o):=fun _ X _ Y=>
    ((D.down H.lip o).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨x,Y,E⟩:=Stream.floor (H.restrict o) T.flat M R
  have Q:=Peak.limit H D R (i:=o) (A:=A) Y (S _ Y)
  rw [rays_ext _ N J.symm K.symm,
    show A+r*(v-o)=B by rw [show r*(v-o)=B-A from div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm N)),
      add_sub_cancel]] at Q
  have :=P.row v
  norm_num only [Nat.reducePow,Nat.reduceAdd,localz] at E Q
  omega

theorem Pair81.six (P:Pair81 z f i l h A B C) (o:F):
    6≤matrix (f ∘ put l) 2 o A:=by
  by_cases S:Spot f l A
  · obtain ⟨u,S⟩:=S
    exact P.full S o
  have Y:Ferry.Stage z f:=⟨P.grid.good,P.grid.tint,P.grid.budget⟩
  have D (w:F):3≤matrix (f ∘ put l) 2 w B:=by
    have :=P.row w
    have L:matrix (f ∘ put l) 2 w A≤6:=le_of_not_gt (fun V=>S (Y.seven V))
    omega
  have L:=small P.grid P.core P.il P.ab (fun h=>lt_of_lt_of_le (by decide) (D h))
  obtain ⟨u,v,I,J,K⟩:∃u v:F,o≠u ∧ o≠v ∧ u≠v:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have T:matrix f 3 l B=matrix (f ∘ put l) 2 o B+
      (matrix (f ∘ put l) 2 u B+matrix (f ∘ put l) 2 v B):=sum_total _ _ _ I J K
  have :=P.row o
  have :=D u
  have :=D v
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Forge
