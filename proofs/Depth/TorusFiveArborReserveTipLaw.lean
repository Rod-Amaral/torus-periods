import TorusFiveArborReserveMajor
namespace Torus.Pencil.Arbor.Depth.Tip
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens
open Torus.Pencil.Arbor.Depth.Reserve
variable {o h₀ j₀:ZMod 3}

def outside (d:ℕ) (r:F) (z:ℕ→ℤ) (i j h:F) (x:ℕ) :=
  cross 5 d r z i (put j (put h x)) + 3*cross 4 d r (child z i) j (put h x) +
  9*cross 3 d r (child (child z i) j) h x

def TipLaw (z:ℕ→ℤ) (i j h:F) (x:ℕ) : Prop :=
  (∀r:F,r≠0→ outside 3 r z i j h x=0 ∧ outside 4 r z i j h x≤81) ∧
  108≤outside 4 1 z i j h x+outside 4 2 z i j h x

def Avoid (z:ℕ→ℤ) (i j h:F) (x:ℕ) : Prop :=
  (∀r:F,r≠0→ outside 3 r z i j h x=0) ∨ (∀r:F,r≠0→ outside 4 r z i j h x=0)
end Torus.Pencil.Arbor.Depth.Tip
