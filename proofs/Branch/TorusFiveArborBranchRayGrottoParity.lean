import TorusFiveArborBranchRayGladeOther
namespace Torus.Pencil.Arbor.Depth.BranchRay.Grotto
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade

/-- A nonzero label must occur twice. The parity obstruction is
independent of the size of the rows. -/
theorem parity (M:F→F→ℕ)
    (Q:∀i:F,M i 0=0 ∨ M i 1=0 ∨ M i 2=0)
    (E:∀j i:F,2*M i j≤sumcol M j)
    (Y:Odd (sumcol M 0+sumcol M 1+sumcol M 2)):
    ∃A:F,sumcol M A=0:=by
  by_contra! L
  have P (j:F):0<M 0 j ∧ 0<M 1 j ∨ 0<M 0 j ∧ 0<M 2 j ∨ 0<M 1 j ∧ 0<M 2 j:=by
    have :=L j
    have :=E j 0
    have :=E j 1
    have :=E j 2
    unfold sumcol at *
    omega
  have U (j:F) (J:M 0 j=0 ∨ M 1 j=0 ∨ M 2 j=0):2∣sumcol M j:=by
    have :=E j 0
    have :=E j 1
    have :=E j 2
    unfold sumcol at *
    omega
  have V (j:F):M 0 j=0 ∨ M 1 j=0 ∨ M 2 j=0:=by
    have :=Q 0
    have :=Q 1
    have :=Q 2
    have :=P 0
    have :=P 1
    have :=P 2
    rcases Torus.Pencil.Trio.cases3 j with rfl|rfl|rfl <;>omega
  obtain ⟨k,K⟩:=Y
  have :=U 0 (V 0)
  have :=U 1 (V 1)
  have :=U 2 (V 2)
  omega

theorem two (Q:∀i u:F,0<matrix g 4 i u→28≤matrix g 4 i u)
    (E:∀i u:F,2*matrix g 4 i u≤groupSize 3 5 g u):
    ∃u v:F,u≠v ∧ Binary 5 g u v:=by
  have L (i:F):matrix g 4 i 0=0 ∨ matrix g 4 i 1=0 ∨ matrix g 4 i 2=0:=by
    have :=Ferry.total g 4 i (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide)
    have :=Q i 0
    have :=Q i 1
    have :=Q i 2
    omega
  have T:=label_total g 5 (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide)
  have S (u:F):sumcol (matrix g 4) u=groupSize 3 5 g u:=(matrix_sum g 4 u).symm
  obtain ⟨w,W⟩:=parity _ L (fun j i=>by rw [S];exact E i j)
    (by rw [S,S,S];exact ⟨121,by omega⟩)
  rw [S] at W
  refine ⟨w+1,w-1,(show ∀w:F,w+1≠w-1 by decide) w,fun x X=>?_⟩
  have Y:g x≠w:=by
    intro N
    have V:0<groupSize 3 5 g w:=Wave.present_iff.mp ⟨x,X,N⟩
    omega
  exact (show ∀u w:F,u≠w→u=w+1 ∨ u=w-1 by decide) _ _ Y

end Torus.Pencil.Arbor.Depth.BranchRay.Grotto
