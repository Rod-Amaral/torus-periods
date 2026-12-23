import TorusFiveArborHorizonAll
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Falcon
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
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall
open Torus.Pencil.Arbor.Depth.Harbor

noncomputable section
open Torus.Pencil.Arbor.Depth.Horizon

namespace Potential
variable {P₀ T U V : ℚ}


def fee (P₀ T : ℚ) : ℚ := P₀ / (T - 1) - P₀ / (P₀ - 1)
def exc (P₀ : ℚ) : ℚ := (P₀ - 2) / (P₀ - 1)
def slope (P₀ : ℚ) : ℚ := P₀/2 - exc P₀
def weight (P₀ T : ℚ) : ℚ := if T = 2 then P₀ - 2 else fee P₀ T

theorem two (P : 7 ≤ P₀) : weight P₀ 2 = fee P₀ 2 - exc P₀ := by
  simp only [weight, ite_true, fee, exc]
  have H : 0 < P₀ - 1 := by linarith
  field_simp
  ring

theorem excSmall (P : 7 ≤ P₀) : exc P₀ < 1 := by
  unfold exc
  rw [div_lt_iff₀ (by linarith : 0 < P₀ - 1)]
  linarith

theorem bend (P : 7 ≤ P₀) (H : 2 ≤ V) (J : 3 ≤ T) :
    fee P₀ T - P₀ * (V-T) / (T-1)^2 ≤ weight P₀ V := by
  have Y : 0 < V - 1 := by linarith
  have Z : 0 < T - 1 := by linarith
  have E : fee P₀ V - (fee P₀ T - P₀ * (V-T)/(T-1)^2) =
      P₀ * (V-T)^2 / ((V-1)*(T-1)^2) := by
    unfold fee
    have I : 0 < P₀ - 1 := by linarith
    field_simp
    ring
  by_cases L : V = 2
  · subst V
    rw [two P]
    have W : 1 ≤ P₀ * (2-T)^2 / ((2-1)*(T-1)^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ P₀ - 4 by linarith) (sq_nonneg (2-T)),
        mul_nonneg (show 0 ≤ T - 3 by linarith) (show 0 ≤ 3*T - 5 by linarith)]
    linarith [excSmall P]
  rw [weight, ite_eq_right L]
  have I : 0 < P₀ := by linarith
  exact sub_nonneg.mp (E.symm ▸ (by positivity : 0 ≤ P₀ * (V-T)^2 / ((V-1)*(T-1)^2)))

theorem linear (P : 7 ≤ P₀) (H : V = 2 ∨ 3 ≤ V) :
    fee P₀ 3 + (3-V)*slope P₀ ≤ weight P₀ V := by
  rcases H with rfl|H
  · rw [two P]
    unfold fee slope
    exact le_of_eq (by ring)
  apply le_trans _ (bend P (by linarith : 2 ≤ V) (le_refl 3))
  unfold slope
  nlinarith [mul_nonneg (show 0 ≤ V-3 by linarith)
    (show 0 ≤ P₀/4 - exc P₀ by linarith [excSmall P])]

end Potential

end

end Torus.Pencil.Arbor.Depth.Falcon
