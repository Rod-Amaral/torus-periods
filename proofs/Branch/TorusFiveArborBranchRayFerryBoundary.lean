import TorusFiveArborBranchRayFerryLead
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

theorem Stage.high (G:Stage z f) (W:Orchard.Mixed 3 f)
    (U:A≠B) (V:A≠C) (Y:B≠C) (l:F):
    6≤matrix f 3 l B ∨ 6≤matrix f 3 l C:=by
  have P:=G.triple l B
  have D:=G.triple l C
  have X:=G.all18 W l A
  have Z:=total f 3 l U V Y
  omega

theorem Stage.border (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (S:Spot f i A) (X:matrix f 3 i A=15)
    (P:6≤matrix f 3 l B):matrix f 3 h C≤3:=by
  by_contra! L
  have :=G.triple h C
  exact G.prohibit W I J K U V Y S (G.spread W P) (G.spread W (by omega)) (.inl X.ge)

theorem Stage.edge_zero (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (S:Spot f i A) (X:matrix f 3 i A=15)
    (P:6≤matrix f 3 l B) (Q:6≤matrix f 3 h B):matrix f 3 l C=0:=by
  have R:=G.charge W I J K S (sides _ I J K U V Y (by omega) (by omega))
  have L:=G.border W J I K.symm U V Y S X Q
  have M:=G.border W I J K U V Y S X P
  have T:=total f 3 l U V Y
  have Z:=total f 3 h U V Y
  by_contra! N
  have E:=pair_bound G.good G.tint I.symm K J V.symm Y.symm U (by omega)
  have :=G.all18 W l B
  have E':=pair_bound G.good G.tint J.symm K.symm I V.symm Y.symm U (by omega)
  omega

structure Pattern (f:ℕ→F) (i A B C:F):Prop where
  ab:A≠B
  ac:A≠C
  bc:B≠C
  solid:Spot f i A
  a:matrix f 3 i A=15
  b:matrix f 3 i B=12
  c:matrix f 3 i C=0
  off:∀l:F,i≠l → matrix f 3 l A=9 ∧ matrix f 3 l B=18 ∧ matrix f 3 l C=0

theorem Stage.neighbors (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (S:Spot f i A) (X:matrix f 3 i A=15)
    (P:6≤matrix f 3 l B):Pattern f i A B C:=by
  have Q:6≤matrix f 3 h B:=by
    have :=G.border W I J K U V Y S X P
    have :=G.high W U V Y h
    omega
  have L:=G.edge_zero W I J K U V Y S X P Q
  have M:=G.edge_zero W J I K.symm U V Y S X Q P
  have R:=G.charge W I J K S (sides _ I J K U V Y (by omega) (by omega))
  have T:=total f 3 l U V Y
  have Z:=total f 3 h U V Y
  have D:=total f 3 i U V Y
  have L₁:=G.all18 W l B
  have L₂:=G.all18 W h B
  have Z₁:=pair_bound G.good G.tint J.symm K.symm I V U Y.symm (by omega)
  have Z₂:=G.binary W U V Y S
  refine ⟨U,V,Y,S,X,by omega,by omega,fun t N=>?_⟩
  rcases (show ∀i l h t:F,i≠l→i≠h→l≠h→i≠t→t=l ∨ t=h by decide) i l h t I J K N
    with rfl|rfl <;>omega

theorem Stage.pattern (G:Stage z f) (W:Orchard.Mixed 3 f) (S:Spot f i A):
    ∃A B C:F,Pattern f i A B C:=by
  obtain ⟨A,S,X⟩:=G.lead W S
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  obtain ⟨B,C,U,V,Y⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) A⟩
  rcases G.high W U V Y l with P|P
  · exact ⟨A,B,C,G.neighbors W I J K U V Y S X P⟩
  exact ⟨A,C,B,G.neighbors W I J K V U Y.symm S X P⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
