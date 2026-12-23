import TorusFiveArborBranchRayGlenSpots
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glen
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

theorem first (G:Cup 3 3 3 7 z f)
    (P:Pair81 (child z o) (f ∘ put o) i l h A B C)
    (W:matrix (f ∘ put o) 3 l A=18) (R:r≠0):
    Matrix.rays (matrix f 4) o A r≤27:=by
  by_contra! L
  apply eighteen P W r
  intro x X K
  have E:=Peak.limit G.good G.tint R (i:=o) (A:=A) X K
  norm_num only [Nat.reducePow,Nat.reduceAdd] at E
  omega

theorem count171 (G:Cup 3 3 3 7 z f)
    (P:Pair81 (child z o) (f ∘ put o) i l h A B C)
    (W:matrix (f ∘ put o) 3 l A=18):
    171≤groupSize 3 5 f A:=by
  obtain ⟨u,v,I,J,K⟩:∃u v:F,o≠u ∧ o≠v ∧ u≠v:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have X:=first G P W one_ne_zero
  have Y:=first G P W (by decide:(-1:F)≠0)
  have Z:=charges f A 4 I J K
  have E:matrix f 4 o A=matrix (f ∘ put o) 3 i A+
      (matrix (f ∘ put o) 3 l A+matrix (f ∘ put o) 3 h A):=
    sum_total _ _ _ P.il P.ih P.lh
  have D:matrix (f ∘ put o) 3 i A=27:=full_size P.core
  have :=(left_count P.swap 0).1
  rw [sum_total _ _ _ I J K]
  omega

theorem pair_major (G:Cup 3 3 3 7 z f)
    (P:Pair81 (child z o) (f ∘ put o) i l h A B C):
    153≤groupSize 3 5 f A:=by
  by_cases X:matrix (f ∘ put o) 3 l A=18
  · exact le_trans (by decide) (count171 G P X)
  by_cases Y:matrix (f ∘ put o) 3 h A=18
  · exact le_trans (by decide) (count171 G P.swap Y)
  obtain ⟨u,v,I,J,K⟩:∃u v:F,o≠u ∧ o≠v ∧ u≠v:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have F₁:=far G (by decide) P.core one_ne_zero
  have F₂:=far G (by decide) P.core (by decide:(-1:F)≠0)
  have Z:=charges f A 4 I J K
  have E:matrix f 4 o A=matrix (f ∘ put o) 3 i A+
      (matrix (f ∘ put o) 3 l A+matrix (f ∘ put o) 3 h A):=
    sum_total _ _ _ P.il P.ih P.lh
  have D:matrix (f ∘ put o) 3 i A=27:=full_size P.core
  have V:Ferry.Stage (child z o) (f ∘ put o):=⟨P.grid.good,P.grid.tint,P.grid.budget⟩
  have :=(left_count P 0).1
  have :=(left_count P.swap 0).1
  have :=V.triple l A
  have :=V.triple h A
  have U (r:F) (R:r≠0):Matrix.rays (matrix f 4) o A r≤39:=by
    have :=far G (by decide) P.core R
    rw [Matrix.rays] at *
    have D (u B:F):matrix f 4 u B=3*matrix f 3 u B:=
      Refract.scale (k:=1) (t:=2) (G.good.restrict u).lip (G.tint.down G.good.lip u) B
    norm_num only [Nat.reducePow,Nat.reduceAdd] at *
    have :=D (o+1) (A+r)
    have :=D (o-1) (A-r)
    omega
  have :=U 1 one_ne_zero
  have :=U (-1) (by decide)
  rw [sum_total _ _ _ I J K]
  norm_num only [Nat.reducePow,Nat.reduceAdd] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Glen
