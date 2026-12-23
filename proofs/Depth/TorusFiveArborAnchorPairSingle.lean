import TorusFiveArborAnchorPairCross
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.AnchorPair
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t m j q r e : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
variable {c s t₀ r₀ e₀ L R C D G V W X Y Z : F}
open Torus.Chain.Canopy Torus.Chain.Canopy.Last
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Orders
variable {α β γ ξ η δ : F}

variable {u v w : Place}

def twice (z:ℕ→ℤ) (i h A:F) :=
  ∃α β:F, α≠β ∧ label z i h α=A ∧ label z i h β=A

def seen (z:ℕ→ℤ) (i A:F) := ∃ h α:F, label z i h α=A

theorem Flank.fromOther (T:Flank z i l) (U:varying z i h) (M:varying z i c)
    (Q:label z i h α=A) (R₀:label z i c β=A) (J:seen z l A) :
    Tie z ⟨i,h,α⟩ ⟨i,c,β⟩ 5 := by
  obtain ⟨k,t,E⟩:=J
  exact (T.outside U (E.trans Q.symm)).bridge (T.outside M (E.trans R₀.symm))

theorem Flank.unique (T:Flank z i l) (U:varying z i h) (M:varying z i c) (N:c≠h)
    (P:twice z i h A) (J:seen z l A) (γ:F) : label z i c γ≠A := by
  intro E
  obtain ⟨α,β,B₀,D₀,E₀⟩:=P
  have B₁:=T.adjacent U N (T.fromOther U M D₀ E J)
  have B₂:=T.adjacent U N (T.fromOther U M E₀ E J)
  exact T.apart U B₀ (B₁.bridge B₂)

end

end Torus.Pencil.Arbor.Depth.AnchorPair
