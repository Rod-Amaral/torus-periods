import TorusFiveArborTangentSplit
namespace Torus.Pencil.Arbor.Depth.Tangent
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan

noncomputable def colors (m:ℕ) (g:ℕ→F→F) : Finset F :=
  univ.filter (fun A=>∃x<p^m,∃α,g x α=A)

theorem mem_colors : A∈colors m g ↔ ∃x<p^m,∃α,g x α=A:=by simp [colors]

theorem present (X:x<p^m) (g:ℕ→F→F) (α:F):g x α∈colors m g:=
  mem_colors.mpr ⟨x,X,α,rfl⟩

noncomputable def layout (m:ℕ) (g:ℕ→F→F) (i:F) : Finset F :=
  colors m (Torus.Chain.Canopy.Last.branch g i)

theorem shrinks (i:F):layout m g i⊆colors (m+1) g:=by
  intro A Y
  obtain ⟨x,X,α,rfl⟩:=mem_colors.mp Y
  exact present (put_lt i X) g α

theorem private_line (W:marked m g i):∃A r,Private (layout m g) i A r:=by
  obtain ⟨A,r,R,U,T⟩:=W.line
  refine ⟨A,r,R,?_,?_⟩
  · by_contra Q
    exact U (fun x X α E=>Q (mem_colors.mpr ⟨x,X,α,E⟩))
  intro j J Y
  obtain ⟨x,X,α,E⟩:=mem_colors.mp Y
  exact T j J _ X α E


end Torus.Pencil.Arbor.Depth.Tangent
