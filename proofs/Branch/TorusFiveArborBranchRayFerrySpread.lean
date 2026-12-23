import TorusFiveArborBranchRayFerryEighteen
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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

theorem Stage.gap (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:o≠l) (J:o≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (X:6≤matrix (f ∘ put i) 2 o A)
    (L:matrix (f ∘ put i) 2 l A=0) (P:matrix (f ∘ put i) 2 h A=0):
    0<matrix (f ∘ put i) 2 l B:=by
  by_contra! R
  have E:=pair_bound (G.good.restrict i) (G.tint.down G.good.lip i)
    I J K V U Y.symm (by omega)
  have D:=total (f ∘ put i) 2 l U V Y
  have D':=total (f ∘ put i) 2 h U V Y
  have N:matrix f 3 i C=matrix (f ∘ put i) 2 o C+
      (matrix (f ∘ put i) 2 l C+matrix (f ∘ put i) 2 h C):=
    sum_total _ _ _ I J K
  exact G.no18 W (G.seven (i:=i) (o:=l) (A:=C) (by omega)) (by omega)

theorem Stage.spread (G:Stage z f) (W:Orchard.Mixed 3 f)
    (X:6≤matrix f 3 i A):Broad f i A:=by
  refine ⟨X,fun _ o=>?_⟩
  by_contra! L
  obtain ⟨l,h,I,J,K⟩:∃l h:F,o≠l ∧ o≠h ∧ l≠h:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  obtain ⟨B,C,U,V,Y⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) A⟩
  have N:matrix f 3 i A=matrix (f ∘ put i) 2 o A+
      (matrix (f ∘ put i) 2 l A+matrix (f ∘ put i) 2 h A):=
    sum_total _ _ _ I J K
  have E:=G.gap W I J K U V Y (X.trans L) (by omega) (by omega)
  have F₁:=G.gap W I J K V U Y.symm (X.trans L) (by omega) (by omega)
  have E₁:=pair_bound (G.good.restrict i) (G.tint.down G.good.lip i)
    I.symm K J U.symm Y V E
  have E₂:=pair_bound (G.good.restrict i) (G.tint.down G.good.lip i)
    I.symm K J V.symm Y.symm U F₁
  have D:=total (f ∘ put i) 2 h U V Y
  omega

theorem Stage.spot_bound (G:Stage z f) (W:Orchard.Mixed 3 f) (S:Spot f i A):
    12≤matrix f 3 i A ∧ matrix f 3 i A≤15:=by
  have L:=S.nine
  have X:=G.spread W (le_trans (by decide) L)
  have Y:=lt_of_not_ge (G.no18 W S)
  have D:=G.triple i A
  obtain ⟨o,T⟩:=S
  have M:matrix (f ∘ put i) 2 o A=9:=full_size T
  have U:9<matrix f 3 i A:=by
    by_contra! R
    have :=X.2 R o
    omega
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
