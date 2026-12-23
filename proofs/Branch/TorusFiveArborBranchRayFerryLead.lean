import TorusFiveArborBranchRayFerrySpread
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

theorem Stage.off (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:o≠l) (J:o≠h) (K:l≠h)
    (S:Solid 3 2 ((f ∘ put i) ∘ put o) A):
    matrix (f ∘ put i) 2 l A+matrix (f ∘ put i) 2 h A≤6:=by
  have P:matrix f 3 i A=matrix (f ∘ put i) 2 o A+
      (matrix (f ∘ put i) 2 l A+matrix (f ∘ put i) 2 h A):=
    sum_total _ _ _ I J K
  have U:=G.spot_bound W (i:=i) (A:=A) ⟨o,S⟩
  have D:matrix (f ∘ put i) 2 o A=9:=full_size S
  omega

theorem Stage.empty (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:o≠l) (J:o≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (S:Solid 3 2 ((f ∘ put i) ∘ put o) A)
    (Q:0<matrix (f ∘ put i) 2 l B):matrix f 3 i C=0:=by
  have X:=G.off W I J K S
  have D:matrix (f ∘ put i) 2 o A=9:=full_size S
  have L:=pair_bound (G.good.restrict i) (G.tint.down G.good.lip i)
    I.symm K J U.symm Y V Q
  have Z:=total (f ∘ put i) 2 h U V Y
  have L':=pair_bound (G.good.restrict i) (G.tint.down G.good.lip i)
    J.symm K.symm I U.symm Y V (by omega)
  have Z':=total (f ∘ put i) 2 o U V Y
  have P:matrix f 3 i C=matrix (f ∘ put i) 2 o C+
      (matrix (f ∘ put i) 2 l C+matrix (f ∘ put i) 2 h C):=
    sum_total _ _ _ I J K
  omega

theorem Stage.binary (G:Stage z f) (W:Orchard.Mixed 3 f)
    (U:A≠B) (V:A≠C) (Y:B≠C)
    (S:Spot f i A):matrix f 3 i B=0 ∨ matrix f 3 i C=0:=by
  obtain ⟨o,S⟩:=S
  obtain ⟨l,h,I,J,K⟩:∃l h:F,o≠l ∧ o≠h ∧ l≠h:=
    ⟨o+1,o-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) o⟩
  have X:=G.off W I J K S
  have D:=total (f ∘ put i) 2 l U V Y
  by_cases P:0<matrix (f ∘ put i) 2 l B
  · exact .inr (G.empty W I J K U V Y S P)
  exact .inl (G.empty W I J K V U Y.symm S (by omega))

theorem Stage.lead (G:Stage z f) (W:Orchard.Mixed 3 f) (S:Spot f i A):
    ∃B:F,Spot f i B ∧ matrix f 3 i B=15:=by
  have X:=G.spot_bound W S
  have M:=G.triple i A
  by_cases T:matrix f 3 i A=15
  · exact ⟨A,S,T⟩
  obtain ⟨B,C,U,V,Y⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) A⟩
  have D:=total f 3 i U V Y
  rcases G.binary W U V Y S with Z|Z
  · exact ⟨C,G.forced S V.symm (by omega),by omega⟩
  exact ⟨B,G.forced S U.symm (by omega),by omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
