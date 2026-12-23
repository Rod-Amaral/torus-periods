import TorusFiveArborBranchRayFerryTight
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

theorem Stage.opposed (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (S:Spot f i A) (X:18≤matrix f 3 i A)
    (D:18≤matrix f 3 l A) (E:9≤matrix f 3 l B) (F₁:9≤matrix f 3 h C)
    (L:0<matrix f 3 i C):False:=by
  have P:Broad f l B:=by
    apply Broad.of_nine E
    intro N
    exact G.tight W D (G.forced N U (by omega))
      (sides _ I.symm K J U V Y (by omega) (by omega))
  by_cases N:Spot f h C
  · exact G.prohibit W J.symm K.symm I V.symm Y.symm U N
      (Broad.of_twelve (by omega)) P (.inr (.inl (by omega)))
  exact G.prohibit W I J K U V Y S P (Broad.of_nine F₁ N) (.inl (by omega))

theorem Stage.no18 (G:Stage z f) (W:Orchard.Mixed 3 f)
    (S:Spot f i A) (X:18≤matrix f 3 i A):False:=by
  have L (r:F) (R:r≠0):0<Matrix.rays (matrix f 3) i A r:=by
    by_contra! L
    obtain ⟨D,E,_,_⟩:=G.adjacent W R (Nat.eq_zero_of_le_zero L)
    obtain ⟨I,J,K⟩:i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1:=
      (show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i
    obtain ⟨U,V,Y⟩:A≠A-r ∧ A≠A+r ∧ A-r≠A+r:=
      (show ∀A r:F,r≠0→A≠A-r ∧ A≠A+r ∧ A-r≠A+r by decide) A r R
    have H₁:=total f 3 (i+1) U V Y
    have H₂:=total f 3 (i-1) U V Y
    have A₁:=G.all18 W (i+1) A
    have A₂:=G.all18 W (i-1) A
    rw [Matrix.rays] at L
    rcases Landing.exc W i A R with M|M
    · exact G.opposed W I J K U V Y S X (by omega) (by omega) (by omega) M
    exact G.opposed W J I K.symm V U Y.symm S X (by omega) (by omega) (by omega) M
  exact G.tight W X S ⟨L 1 (by decide),L 2 (by decide)⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
