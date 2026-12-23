import TorusFiveArborBranchRayGulfBoard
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

/-- The opposite rows and the opposite output trits are exactly the two
nonzero slopes through a cell. -/
theorem Board.wide (G:Board M₁ N r) (Y:0<sumcol M₁ B):N≤sumcol M₁ B+47:=by
  have E (i:F) (Z:0<M₁ i B):N+M₁ i B≤width M₁ i+sumcol M₁ B+31:=by
    have :=G.cross i B
    have :=G.both i B Z
    omega
  have :=G.many
  have :=G.full
  have :=G.bands 0
  have :=G.bands 1
  have :=G.bands 2
  have :=E 0
  have :=E 1
  have :=E 2
  unfold sumcol at *
  omega

theorem Board.small (G:Board M₁ N r) (Y:0<sumcol M₁ B) (Z:M₁ i B=0):
    across M₁ i B r≤17:=by
  have :=G.wide Y
  have :=G.cross i B
  have :=G.bands i
  have :=G.lower i B
  unfold across at *
  omega

theorem across_eq (M:F→F→ℕ) (B r:F) (I:i≠l) (J:i≠h) (K:l≠h):
    across M l (B+r*(l-i)) r=across M i B r:=by
  rw [across,across,rays_ext M I J K,rays_ext M I.symm K J,
    show B+r*(l-i)+r*(i-l)=B by ring, show B+r*(l-i)+r*(h-l)=B+r*(h-i) by ring]
  omega

theorem Board.short (G:Board M₁ N r) (V:∀B:F,0<sumcol M₁ B) (i B:F):
    across M₁ i B r≤22:=by
  by_contra! L
  have E (l C:F) (T:across M₁ l C r=across M₁ i B r):across M₁ i B r≤M₁ l C+15:=by
    have X:0<M₁ l C:=by
      by_contra! W
      have :=G.small (V C) (Nat.eq_zero_of_le_zero W)
      omega
    rw [←T]
    exact Nat.add_le_add_left (G.weak _ _ X) _
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have :=E i B rfl
  have :=E _ _ (across_eq M₁ B r I J K)
  have :=E _ _ (across_eq M₁ B r J I K.symm)
  unfold across at *
  rw [rays_ext _ I J K] at *
  omega

theorem Board.empty (G:Board M₁ N r):∃B:F,sumcol M₁ B=0:=by
  by_contra! L
  have V (B:F):0<sumcol M₁ B:=Nat.pos_of_ne_zero (L B)
  have :=G.short V 0 0
  have :=G.short V 0 1
  have :=G.short V 0 2
  have :=G.add 0 r G.sign
  have :=G.many
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
