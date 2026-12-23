import TorusFiveArborBranchRayFerryRow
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

theorem Broad.of_twelve (X:12≤matrix f 3 i A):Broad f i A:=⟨by omega,by omega⟩

theorem Broad.of_nine (X:9≤matrix f 3 i A) (N:¬Spot f i A):Broad f i A:=by
  refine ⟨by omega,fun _ o=>?_⟩
  by_contra! L
  apply N
  refine ⟨o,Groups.enough ?_⟩
  exact X.trans L

theorem Stage.forced (G:Stage z f) (S:Spot f i B) (U:A≠B)
    (X:15≤matrix f 3 i A):Spot f i A:=by
  by_contra N
  obtain ⟨o,S⟩:=S
  have K (h:F):matrix (f ∘ put i) 2 h A≤6:=le_of_not_gt (fun Y=>N (G.seven Y))
  have Z:matrix (f ∘ put i) 2 o A=0:=by
    obtain ⟨C,V,Y⟩:=Torus.Pencil.Trio.other U
    have D:=total (f ∘ put i) 2 o U Y.symm V.symm
    have T:matrix (f ∘ put i) 2 o B=3^2:=full_size S
    omega
  have R:matrix f 3 i A=matrix (f ∘ put i) 2 o A+
      (matrix (f ∘ put i) 2 (o+1) A+matrix (f ∘ put i) 2 (o-1) A):=
    row_sum (i:=o) 2 (f ∘ put i) A zero_ne_one
  have :=K (o+1)
  have :=K (o-1)
  omega

theorem Stage.shallow (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:i≠l) (J:i≠h) (K:l≠h) (X:18≤matrix f 3 i A)
    (L:matrix f 3 l A≤4) (P:matrix f 3 l A+matrix f 3 h A≤9):False:=by
  let B:=A+1
  let C:=A-1
  have U:A≠B:=by simp [B]
  have V:A≠C:=(show ∀a:F,a≠a-1 by decide) A
  have Y:B≠C:=(show ∀a:F,a+1≠a-1 by decide) A
  have Z:=total f 3 l U V Y
  have D:=total f 3 h U V Y
  have E:=G.all18 W l B
  have F₁:=G.all18 W l C
  have H:=pair_bound G.good G.tint I.symm K J U.symm Y V (by omega)
  have R:=pair_bound G.good G.tint I.symm K J V.symm Y.symm U (by omega)
  have H':=pair_bound G.good G.tint J.symm K.symm I U.symm Y V (by omega)
  have R':=pair_bound G.good G.tint J.symm K.symm I V.symm Y.symm U (by omega)
  omega

theorem Stage.tight (G:Stage z f) (W:Orchard.Mixed 3 f)
    (X:18≤matrix f 3 i A) (S:Spot f i A) (Q:busy (matrix f 3) i A):False:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have P:=G.charge W I J K S Q
  by_cases L:matrix f 3 l A≤4
  · exact G.shallow W I J K X L (by omega)
  exact G.shallow W J I K.symm X (by omega) (by omega)

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
