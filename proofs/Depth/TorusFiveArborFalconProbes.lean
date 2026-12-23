import TorusFiveArborFalconChord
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


theorem affine (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T < U) (K : 3 ≤ U) :
    ∃ c d : ℚ, charge P₀ T U + weight P₀ U < c + d*T ∧
      ∀ V : ℚ, V=2 ∨ 3 ≤ V → c + d*V ≤ weight P₀ V := by
  have E : weight P₀ U = fee P₀ U := by
    rw [weight, ite_eq_right (by linarith : U ≠ 2)]
  rw [E]
  by_cases L : 3 ≤ T
  · refine ⟨fee P₀ T + P₀*T/(T-1)^2, -P₀/(T-1)^2, ?_, ?_⟩
    · apply lt_of_lt_of_eq (show charge P₀ T U + fee P₀ U < fee P₀ T by linarith only [gapPos P H J])
      ring
    intro V Vh
    apply le_trans _ (bend P (by rcases Vh with rfl|Vh <;> linarith : 2 ≤ V) L)
    exact le_of_eq (by ring)
  refine ⟨fee P₀ 3 + 3*slope P₀, -slope P₀, ?_, ?_⟩
  · linarith only [below P H (lt_of_not_ge L) K]
  intro V Vh
  linarith only [linear P Vh]

theorem interval (P : 7 ≤ P₀) (H : T=2 ∨ 3 ≤ T) (J : T ≤ P₀) :
    0 ≤ weight P₀ T ∧ weight P₀ T ≤ P₀-T := by
  rcases H with rfl|H
  · simp only [weight, ite_true]
    constructor <;> linarith
  rw [weight, ite_eq_right (by linarith : T ≠ 2)]
  have a : 0 < T-1 := by linarith
  have b : 0 < P₀-1 := by linarith
  have c : 0 < P₀ := by linarith
  have R : fee P₀ T = (P₀-T)*P₀ / ((T-1)*(P₀-1)) := by
    unfold fee
    field_simp
    ring
  rw [R]
  have d : 0 ≤ P₀-T := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) d

end Potential

end

end Torus.Pencil.Arbor.Depth.Falcon
