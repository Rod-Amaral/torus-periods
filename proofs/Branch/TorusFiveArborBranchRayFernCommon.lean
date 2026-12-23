import TorusFiveArborBranchRayFernBand
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


set_option maxHeartbeats 6000000 in
theorem common (M:F→F→ℕ) (Q:0<N) (E:∀i:F,M i 0+M i 1+M i 2=N)
    (G:∀i A:F,0<M i A → ∀r:F,r≠0 → Matrix.rays M i A r<N):
    ∃A:F,∀i:F,0<M i A:=by
  by_contra! R
  have K (A:F):M 0 A=0 ∨ M 1 A=0 ∨ M 2 A=0:=by
    obtain ⟨i,P⟩:=R A
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>omega
  have X₀:=K 0;have X₁:=K 1;have X₂:=K 2
  have D₀:=E 0;have D₁:=E 1;have D₂:=E 2
  have H00:0<M 0 0 → M 1 1+M 2 2<N ∧ M 1 2+M 2 1<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H01:0<M 0 1 → M 1 2+M 2 0<N ∧ M 1 0+M 2 2<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H02:0<M 0 2 → M 1 0+M 2 1<N ∧ M 1 1+M 2 0<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H10:0<M 1 0 → M 2 1+M 0 2<N ∧ M 2 2+M 0 1<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H11:0<M 1 1 → M 2 2+M 0 0<N ∧ M 2 0+M 0 2<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H12:0<M 1 2 → M 2 0+M 0 1<N ∧ M 2 1+M 0 0<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H20:0<M 2 0 → M 0 1+M 1 2<N ∧ M 0 2+M 1 1<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H21:0<M 2 1 → M 0 2+M 1 0<N ∧ M 0 0+M 1 2<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  have H22:0<M 2 2 → M 0 0+M 1 1<N ∧ M 0 1+M 1 0<N:=by
    intro D;exact ⟨G _ _ D 1 one_ne_zero,G _ _ D 2 (by decide)⟩
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
