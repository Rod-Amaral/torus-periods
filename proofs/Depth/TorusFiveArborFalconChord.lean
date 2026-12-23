import TorusFiveArborFalconGap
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


theorem price (P : 7 ≤ P₀) :
    2*P₀*(P₀-1)/(5*P₀-3) < slope P₀ := by
  have a : 0 < 5*P₀-3 := by linarith
  have b : 0 < P₀-1 := by linarith
  have e : 12 < P₀*(P₀-5)^2 := by
    have d : 4 ≤ (P₀-5)^2 := by nlinarith
    nlinarith
  unfold slope exc
  have d : 0 < P₀*5 - 3 := by linarith
  field_simp
  linarith only [e]

theorem chord (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T < 3) :
    charge P₀ T 3 < (3-T)*slope P₀ := by
  have V : 0 < 3-T := by linarith
  have a : 0 < 5*P₀-3 := by linarith
  have b : 0 < P₀-1 := by linarith
  have d := denPos P H J.le
  have y : 0 ≤ (T-2)*((4*P₀-6)*T-3*P₀+3) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have E : T*(5*P₀-3) ≤ 2*den P₀ T 3 := by
    unfold den
    linarith only [y]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left (price P) V)
  unfold charge
  rw [← mul_div_assoc, div_le_div_iff₀ d a]
  have C := mul_le_mul_of_nonneg_left E
    (show 0 ≤ (3-T)*P₀*(P₀-1) by
      have : 0 < P₀ := by linarith
      positivity)
  linarith only [C]

theorem below (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T < 3) (Y : 3 ≤ U) :
    charge P₀ T U < fee P₀ 3 + (3-T)*slope P₀ - fee P₀ U := by
  linarith only [gapMono P H J.le Y, chord P H J]

end Potential

end

end Torus.Pencil.Arbor.Depth.Falcon
