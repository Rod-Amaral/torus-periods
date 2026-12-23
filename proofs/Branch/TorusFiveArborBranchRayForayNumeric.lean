import TorusFiveArborBranchRayForayCounts
namespace Torus.Pencil.Arbor.Depth.BranchRay.Foray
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

def Cap3 (q a b c:ℕ):Prop:=
  (0<a → b+c≤q) ∧ (0<b → a+c≤q) ∧ (0<c → a+b≤q)

def Pace (p m a:ℕ):Prop:=a<p ∧ (2*m<3*p → 0<a → 2*p≤2*a+m)

theorem high (X:2*q<N) (E:a₁+a₂+a₃=N) (W:b₁+b₂+b₃=m₁) (Y:c₁+c₂+c₃=m₂)
    (J:m₁+m₂=m₃) (V:q<m₁) (U:q<m₂)
    (D₁:Pace N m₃ a₁) (D₂:Pace N m₃ a₂) (D₃:Pace N m₃ a₃)
    (L₁:Cap3 q a₁ b₁ c₁) (L₂:Cap3 q a₂ b₂ c₂) (L₃:Cap3 q a₃ b₃ c₃):False:=by
  unfold Pace at *
  unfold Cap3 at *
  by_cases Z₁:a₁=0
  · omega
  by_cases Z₂:a₂=0
  · omega
  by_cases Z₃:a₃=0
  · omega
  omega

theorem low (X:2*q<N) (E:a₁+a₂+a₃=N) (W:b₁+b₂+b₃=m₁) (Y:c₁+c₂+c₃=N)
    (J:m₁+N=m₃) (V:m₁≤q) (U:0<m₁)
    (D₁:Pace N m₃ a₁) (D₂:Pace N m₃ a₂) (D₃:Pace N m₃ a₃)
    (T₁:Pace N m₃ c₁) (T₂:Pace N m₃ c₂) (T₃:Pace N m₃ c₃)
    (L₁:Cap3 q a₁ b₁ c₁) (L₂:Cap3 q a₂ b₂ c₂) (L₃:Cap3 q a₃ b₃ c₃):False:=by
  unfold Pace at *
  unfold Cap3 at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Foray
