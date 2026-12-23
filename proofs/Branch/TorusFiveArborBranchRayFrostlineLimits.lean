import TorusFiveArborBranchRayFrostlineCycle
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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

abbrev Cell (a b c:ℕ):Prop:=(0<a → b+c≤9) ∧ (0<b → a+c≤9) ∧ (0<c → a+b≤9)

abbrev Limits (a k b c:ℕ):Prop:=
  b+c≤24 ∧ (21≤b+c → b≤13 ∧ c≤13) ∧ (22≤b+c → b≤12 ∧ c≤12) ∧
  (12≤a → 6≤k → b+c≤18)

theorem absent {a b c v₀ v₁ v₂ w₀ w₁ w₂:ℕ}
    (Z:11≤a+b+c) (K:5≤a)
    (V:v₀+v₁+v₂≤18) (W:w₀+w₁+w₂≤18)
    (P₀:Cell a v₀ w₀) (P₁:Cell a v₁ w₁) (P₂:Cell a v₂ w₂)
    (Q₀:Cell b v₀ w₁) (_Q₁:Cell b v₁ w₂) (Q₂:Cell b v₂ w₀)
    (_R₀:Cell c v₀ w₂) (R₁:Cell c v₁ w₀) (R₂:Cell c v₂ w₁)
    (F₀:0<v₂) (F₁:w₂=0) (F₂:0<w₀) (F₃:0<v₁+w₁):
    Limits (a+b+c) a (v₀+v₁+v₂) (w₀+w₁+w₂):=by
  have F₄:0<a:=by omega
  have K₁:=P₂.1 F₄
  have K₂:=P₀.2.2 F₂
  have K₃:=Q₂.2.1 F₀
  have K₄:=Q₂.2.2 F₂
  have K₅:=R₁.2.2 F₂
  have K₆:=R₂.2.1 F₀
  have K₇:=P₁.1 F₄
  clear P₂ _Q₁ _R₀
  unfold Cell at *
  unfold Limits
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
