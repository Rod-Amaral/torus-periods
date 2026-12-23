import TorusFiveArborAnchorPairStrong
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

theorem Flank.outside (T:Flank z i l) (U:varying z i h)
    (Q:label z l c β=label z i h α) :
    Tie z ⟨i,h,α⟩ ⟨l,c,β⟩ 5 := by
  have P:Tie z ⟨i,h,α⟩ ⟨l,c,β⟩ 3:=T.toPair.between rfl rfl (by decide) (by decide)
  have L₀:=P.next Q
  have H:=T.H.restrict i
  have W₀:=(T.full U α).up (H.restrict h)
  have E:=(W₀.up H).extra T.H T.diff (put_lt c (put_lt β (by decide:0<3^3))) L₀
  exact E

theorem Flank.adjacent (T:Flank z i l) (U:varying z i h) (N:c≠h)
    (Q:Tie z ⟨i,h,α⟩ ⟨i,c,β⟩ 5) :
    Tie z ⟨i,h,α⟩ ⟨i,c,β⟩ 6 := by
  have H:=T.H.restrict i
  have W₀:=(T.full U α).up (H.restrict h)
  unfold Tie Place.atX at Q ⊢
  dsimp only at Q ⊢
  rw [dy T.H.lip,pow_succ' _ 4] at Q
  rw [dy T.H.lip,pow_succ' _ 5]
  exact mul_dvd_mul_left _ (W₀.extra H N (put_lt β (by decide:0<3^3))
    (Int.dvd_of_mul_dvd_mul_left (by decide:(3:ℤ)≠0) Q))

end

end Torus.Pencil.Arbor.Depth.AnchorPair
