import TorusFiveArborBranchRayGulfColumn
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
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
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate

theorem heavy (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put o) ∘ put i) A) (M:groupSize 3 5 f A≤162):
    69≤matrix f 4 o A:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have D:matrix (f ∘ put o) 3 i A=27:=full_size S
  have V:matrix f 4 o A=matrix (f ∘ put o) 3 i A+
      (matrix (f ∘ put o) 3 l A+matrix (f ∘ put o) 3 h A):=
    sum_total _ _ _ I J K
  have Q:=G.down o
  have L:=next15 Q S I
  have Y:=next15 Q S J
  by_contra! Z
  have N:¬Solid 3 3 ((f ∘ put o) ∘ put l) A:=fun H=>by
    have :matrix (f ∘ put o) 3 l A=27:=full_size H
    omega
  unfold Solid at N
  push Not at N
  obtain ⟨x,X,M⟩:=N
  let B:=f (put o (put l x))
  have U:A≠B:=Ne.symm M
  obtain ⟨C,F₁,F₂⟩:=Torus.Pencil.Trio.other U
  have P:0<matrix (f ∘ put o) 3 l B:=Wave.present_iff.mp ⟨x,X,rfl⟩
  have E:=Q.single (by decide) S I U F₂.symm F₁.symm P J K
  have T:=total (f ∘ put o) 3 h U F₂.symm F₁.symm
  have R:0<matrix (f ∘ put o) 3 h B:=by
    norm_num only [Nat.reduceAdd] at E
    omega
  have Z₁:Pair81 (child z o) (f ∘ put o) i l h A B C:=
    ⟨Q,I,J,K,U,F₂.symm,F₁.symm,S,P,R⟩
  have :=count171 G Z₁
  have :=count171 G Z₁.swap
  have :=(Glen.left_count Z₁ 0).1
  have :=(Glen.left_count Z₁.swap 0).1
  have W:Ferry.Stage (child z o) (f ∘ put o):=⟨Q.good,Q.tint,Q.budget⟩
  have :=W.triple l A
  have :=W.triple h A
  omega

structure Basin5 (z:ℕ→ℤ) (f:ℕ→F) (i o A:F):Prop where
  grid:Cup 3 3 3 7 z f
  core:Solid 3 3 ((f ∘ put i) ∘ put o) A
  small:groupSize 3 5 f A≤162

theorem Basin5.card (G:Basin5 z f i o A):69≤matrix f 4 i A:=heavy G.grid G.core G.small

theorem Basin5.bands (G:Basin5 z f i o A) (j:F):
    15≤matrix (f ∘ put i) 3 j A ∧ matrix (f ∘ put i) 3 j A≤27:=by
  constructor
  · by_cases I:o=j
    · subst j
      exact le_trans (by decide:15≤27) (full_size G.core).ge
    exact next15 (G.grid.down i) G.core I
  exact card_filter_le _ _ |>.trans (card_range _).le

theorem Basin5.sum (G:Basin5 z f i o A):
    69≤Matrix.rays (matrix f 4) i A 1+Matrix.rays (matrix f 4) i A (-1):=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have :=charges f A 4 I J K
  have :=sum_total f 4 A I J K
  have :=G.card
  have :=G.small
  norm_num only [Nat.reduceAdd,Nat.reducePow] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
