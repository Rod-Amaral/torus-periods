import TorusFiveArborBranchRayFenNarrow
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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


def Row (x y z u:ℕ):Prop:=
  x+y+z=9 ∧ u≤3 ∧ x≤u+3 ∧ y+u≤6 ∧ 2*u≤x ∧ 6≤y+2*u ∧
   (0<u→4≤x) ∧ (u<3→4≤y)

def Sideline (c v w:ℕ):Prop:=(0<c→v=w) ∧ (0<v→v<3→c≤1)

theorem twelve
    (E₁:Row a₁ b₁ c₁ m₁) (E₂:Row a₂ b₂ c₂ m₂) (E₃:Row a₃ b₃ c₃ m₃)
    (Q₁:Sideline c₁ m₂ m₃) (Q₂:Sideline c₂ m₃ m₁) (Q₃:Sideline c₃ m₁ m₂)
    (W:b₁=6 ∨ b₂=6 ∨ b₃=6 → b₁+b₂+b₃≤14):
    12≤a₁+a₂+a₃:=by
  unfold Row at *
  unfold Sideline at *
  omega

theorem repeated
    (E₁:Row a₁ b₁ c₁ m₁) (E₂:Row a₂ b₂ c₂ m₂) (E₃:Row a₃ b₃ c₃ m₃)
    (Q₁:Sideline c₁ m₂ m₃) (Q₂:Sideline c₂ m₃ m₁) (Q₃:Sideline c₃ m₁ m₂)
    (V:a₁=6 ∨ a₂=6 ∨ a₃=6 → a₁+a₂+a₃≤13)
    (W:b₁=6 ∨ b₂=6 ∨ b₃=6 → b₁+b₂+b₃≤13)
    (P:a₁=6 ∨ a₂=6 ∨ a₃=6):
    (b₁=6 ∨ b₂=6 ∨ b₃=6) ∧
    ((a₁=6 ∧ a₂=6) ∨ (a₂=6 ∧ a₃=6) ∨ (a₃=6 ∧ a₁=6) ∨
     (b₁=6 ∧ b₂=6) ∨ (b₂=6 ∧ b₃=6) ∨ (b₃=6 ∧ b₁=6)):=by
  unfold Row at *
  unfold Sideline at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
