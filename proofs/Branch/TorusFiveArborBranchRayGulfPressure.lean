import TorusFiveArborBranchRayGulfWide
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

theorem Basin5.adjacent (G:Basin5 z f i o A) (I:i≠l) (J:i≠h) (K:l≠h):
    84≤matrix f 4 i A+matrix f 4 l A:=by
  by_contra! L
  have :=G.card
  have :=beside G.grid G.core I J K
  obtain ⟨_,S⟩:=another G.grid G.core (h:=h) (by omega)
  have :=beside G.grid S J.symm K.symm I
  omega

theorem numbers (L₁:Cap3 30 a₁ b₁ c₁) (L₂:Cap3 30 a₂ b₂ c₂)
    (L₃:Cap3 30 a₃ b₃ c₃) (Q:a₁+a₂+a₃=n) (K:c₁+c₂+c₃=m)
    (J:b₁+b₂+b₃=k) (N:69≤n) (D:n≤81) (U:84≤k+n) (V:84≤k+m) (W:84≤n+m)
    (X:a₁<n ∧ a₂<n ∧ a₃<n) (Y:a₁=0 ∨ a₂=0 ∨ a₃=0)
    (X₁:54≤m→(30<c₁ ∨ 30<c₂ ∨ 30<c₃) ∧ c₁<m ∧ c₂<m ∧ c₃<m) (X₂:54≤k→(30<b₁ ∨ 30<b₂ ∨ 30<b₃) ∧ b₁<k ∧ b₂<k ∧ b₃<k)
    (Z₁:0<a₁ → n≤a₁+47) (Z₂:0<a₂ → n≤a₂+47) (Z₃:0<a₃ → n≤a₃+47):
    False:=by
  unfold Cap3 at *
  rcases Y with Y|Y|Y <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
