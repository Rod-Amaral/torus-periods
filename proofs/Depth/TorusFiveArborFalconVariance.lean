import TorusFiveArborFalconCantelli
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


theorem envelope {R E C₁ C₂ : ℚ} (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T ≤ U)
    (r : R ≤ P₀*(P₀-1))
    (V : R*(P₀*(P₀-1))*(T-1)^2 ≤ (P₀*(P₀-1)-R)*(E-P₀*(P₀-1)*T^2))
    (D : E+C₁+C₂ = P₀*(P₀*T)+(P₀*T)^2)
    (A : (P₀*T)^2 ≤ P₀*C₁) (B : (P₀*T)^2 ≤ U*C₂) :
    R ≤ P₀*charge P₀ T U := by
  have a : 0 < P₀ := by linarith
  have b : 0 < U := by linarith
  have c : P₀*T^2 ≤ C₁ := by
    apply le_of_mul_le_mul_left _ a
    linarith only [A]
  have F₀ : U*(E-P₀*(P₀-1)*T^2) ≤ P₀^2*T*(U-T) := by
    linarith only [congrArg (fun x:ℚ=>U*x) D, mul_le_mul_of_nonneg_left c b.le, B]
  have Y := mul_le_mul_of_nonneg_left F₀ (sub_nonneg.mpr r)
  have Z := mul_le_mul_of_nonneg_left V b.le
  unfold charge
  rw [← mul_div_assoc, le_div_iff₀ (denPos P H J)]
  apply le_of_mul_le_mul_left _ a
  unfold den
  linarith only [Z,Y]

end Potential

end

end Torus.Pencil.Arbor.Depth.Falcon
