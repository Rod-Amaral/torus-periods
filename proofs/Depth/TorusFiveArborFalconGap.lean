import TorusFiveArborFalconWeights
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


def den (P₀ T U : ℚ) : ℚ := (P₀-1)*U*(T-1)^2 + P₀*T*(U-T)
def charge (P₀ T U : ℚ) : ℚ := (P₀-1)*P₀*T*(U-T) / den P₀ T U

theorem denPos (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T ≤ U) : 0 < den P₀ T U := by
  have a : 0 < P₀-1 := by linarith
  have b : 0 < T-1 := by linarith
  have c : 0 < U := by linarith
  have d : 0 ≤ U-T := by linarith
  have e : 0 < P₀ := by linarith
  have f : 0 < T := by linarith
  unfold den
  positivity

theorem gap (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T ≤ U) :
    fee P₀ T - fee P₀ U - charge P₀ T U =
    (P₀ * (T+P₀-1)/(T-1)) * ((U-T)/(U-1)) * ((U-T)/den P₀ T U) := by
  have a : 0 < P₀-1 := by linarith
  have b : 0 < T-1 := by linarith
  have c : 0 < U-1 := by linarith
  have d := denPos P H J
  unfold fee charge
  field_simp
  unfold den
  ring

theorem gapPos (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T < U) :
    charge P₀ T U < fee P₀ T - fee P₀ U := by
  rw [← sub_pos, gap P H J.le]
  have a : 0 < P₀ := by linarith
  have b : 0 < T-1 := by linarith
  have c : 0 < U-1 := by linarith
  have d := denPos P H J.le
  have e : 0 < T+P₀-1 := by linarith
  have f : 0 < U-T := by linarith
  positivity

theorem gapMono (P : 7 ≤ P₀) (H : 2 ≤ T) (J : T ≤ V) (K : V ≤ U) :
    fee P₀ T - fee P₀ V - charge P₀ T V ≤
    fee P₀ T - fee P₀ U - charge P₀ T U := by
  rw [gap P H J, gap P H (J.trans K)]
  have a : 0 < P₀ := by linarith
  have b : 0 < T-1 := by linarith
  have c : 0 < U-1 := by linarith
  have d := denPos P H J
  have e : 0 < T+P₀-1 := by linarith
  have f : 0 ≤ U-T := by linarith
  have h : 0 ≤ V-T := by linarith
  have i : 0 < V-1 := by linarith
  have j := denPos P H (J.trans K)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ i c]
    nlinarith
  rw [div_le_div_iff₀ d j]
  have z : 0 ≤ (P₀-1)*T*(T-1)^2*(U-V) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
      (sub_nonneg.mpr K)
  unfold den
  linarith only [z]

end Potential

end

end Torus.Pencil.Arbor.Depth.Falcon
