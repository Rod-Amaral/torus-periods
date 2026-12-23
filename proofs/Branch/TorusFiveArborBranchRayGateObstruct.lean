import TorusFiveArborBranchRayGateLocal
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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

def Dominant (f:ℕ→F) (i A:F):Prop:=∃o:F,Solid 3 3 ((f ∘ put i) ∘ put o) A

theorem another (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put i) ∘ put o) A) (D:54<matrix f 4 h A):
    Dominant f h A:=by
  by_contra Z
  have E:Orchard.Mixed 3 (f ∘ put h):=by
    intro v B V
    have :=Foray.same G (by decide) S V
    subst B
    exact Z ⟨v,V⟩
  have H:=G.down h
  have J:Ferry.Stage (child z h) (f ∘ put h):=⟨H.good,H.tint,H.budget⟩
  have K:matrix f 4 h A=sumcol (matrix (f ∘ put h) 3) A:=matrix_sum _ _ _
  rw [sumcol] at K
  have :=J.all18 E 0 A
  have :=J.all18 E 1 A
  have :=J.all18 E 2 A
  omega

theorem twice (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put i) ∘ put o) A) (I:i≠l) (J:i≠h) (K:l≠h)
    (M:matrix f 4 l A<27):Dominant f h A:=by
  have :=beside G S I J K
  exact another G S (by omega)

structure Fork (z:ℕ→ℤ) (f:ℕ→F) (i l h A r:F):Prop where
  grid:Cup 3 3 3 7 z f
  il:i≠l
  ih:i≠h
  lh:l≠h
  left:Dominant f i A
  right:Dominant f h A
  low:matrix f 4 l A<27
  sign:r≠0
  quiet:∀x<3^5,f x=A → load 5 4 r z x≤26

theorem fork (G:Cup 3 3 3 7 z f)
    (S:Solid 3 3 ((f ∘ put i) ∘ put o) A)
    (R:r≠0) (W:∀x<3^5,f x=A → load 5 4 r z x≤26):
    ∃l h:F,Fork z f i l h A r:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  rcases few G S I J K R W with M|M
  · exact ⟨l,h,G,I,J,K,⟨o,S⟩,twice G S I J K M,M,R,W⟩
  exact ⟨h,l,G,J,I,K.symm,⟨o,S⟩,twice G S J I K.symm M,M,R,W⟩

theorem opening (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put o) A)
    (R:r≠0) (M:162<Matrix.rays (matrix f 5) i A r):
    ∃u v:F,Fork (child z i) (f ∘ put i) l u v A r:=by
  apply fork ((Forge.top H T).down i) S R
  intro x X C
  have :=Peak.limit H T R (i:=i) (A:=A) X C
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
