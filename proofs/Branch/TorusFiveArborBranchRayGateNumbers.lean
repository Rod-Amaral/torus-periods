import TorusFiveArborBranchRayGateObstruct
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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

def Close (n m w:ℕ):Prop:=w<n ∧ n≤w+13 ∧ m+n≤w+26

def Found (n m u v w:ℕ):Prop:=Close n m u ∨ Close n m v ∨ Close n m w

theorem excluded (L₁:Cap3 26 a₁ b₁ c₁) (L₂:Cap3 26 a₂ b₂ c₂)
    (L₃:Cap3 26 a₃ b₃ c₃) (J:84≤b₁+b₂+b₃+(c₁+c₂+c₃)) (T:63≤a₁+a₂+a₃):
    26<a₁ ∨ 26<a₂ ∨ 26<a₃:=by
  unfold Cap3 at *
  omega

theorem reverse (L₁:Cap3 q a₁ b₁ c₁):Cap3 q c₁ b₁ a₁:=by
  unfold Cap3 at *
  omega

theorem separated (L₁:Cap3 26 a₁ b₁ c₁) (L₂:Cap3 26 a₂ b₂ c₂)
    (L₃:Cap3 26 a₃ b₃ c₃) (N:26<a₁) (P:26<c₂)
    (X:a₁<n) (Y:c₂<m) (Q:a₁+a₂+a₃=n) (K:c₁+c₂+c₃=m)
    (J:b₁+b₂+b₃=k) (O:0<k):
    Close n k a₁ ∨ Close m k c₂:=by
  unfold Close
  unfold Cap3 at *
  omega

theorem select (L₁:Cap3 26 a₁ b₁ c₁) (L₂:Cap3 26 a₂ b₂ c₂)
    (L₃:Cap3 26 a₃ b₃ c₃) (Q:a₁+a₂+a₃=n) (K:c₁+c₂+c₃=m)
    (J:b₁+b₂+b₃=k) (O:0<k) (N:63≤n) (P:63≤m) (U:84≤k+n) (V:84≤k+m)
    (X:a₁<n ∧ a₂<n ∧ a₃<n) (Y:c₁<m ∧ c₂<m ∧ c₃<m):
    Found n k a₁ a₂ a₃ ∨ Found m k c₁ c₂ c₃:=by
  have E:=excluded L₁ L₂ L₃ (by omega) (by omega)
  have D:=excluded (reverse L₁) (reverse L₂) (reverse L₃) (by omega) (by omega)
  unfold Found
  rcases E with E|E|E <;>rcases D with D|D|D
  · have :=L₁.1 (by omega);omega
  · have :=separated L₁ L₂ L₃ E D X.1 Y.2.1 Q K J O;tauto
  · have :=separated L₁ L₃ L₂ E D X.1 Y.2.2 (by omega) (by omega) (k:=k) (by omega) O;tauto
  · have :=separated L₂ L₁ L₃ E D X.2.1 Y.1 (by omega) (by omega) (k:=k) (by omega) O;tauto
  · have :=L₂.1 (by omega);omega
  · have :=separated L₂ L₃ L₁ E D X.2.1 Y.2.2 (by omega) (by omega) (k:=k) (by omega) O;tauto
  · have :=separated L₃ L₁ L₂ E D X.2.2 Y.1 (by omega) (by omega) (k:=k) (by omega) O;tauto
  · have :=separated L₃ L₂ L₁ E D X.2.2 Y.2.1 (by omega) (by omega) (k:=k) (by omega) O;tauto
  have :=L₃.1 (by omega);omega

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
