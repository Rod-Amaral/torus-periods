import TorusFiveArborFalconProbes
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


theorem sqMean {ι : Type} (A : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ A, f i)^2 ≤ (#A : ℚ)*(∑ i ∈ A, (f i)^2) := by
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _=> (1:ℚ)) f

theorem singleVar {ι : Type} (A : Finset ι) (f : ι → ℚ)
    (H : ∑ i ∈ A, f i = (#A:ℚ)*T) :
    let R : ℚ := #(A.filter fun i=>f i = 1)
    R*(#A:ℚ)*(T-1)^2 ≤ ((#A:ℚ)-R)*((∑ i ∈ A, (f i)^2)-(#A:ℚ)*T^2) := by
  let B := A.filter fun i=>f i=1
  let g := fun i=>f i - T
  have K : B ⊆ A := filter_subset _ _
  have E : ∑ i ∈ B, g i = (#B:ℚ)*(1-T) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ J=>congrArg (· - T) (mem_filter.mp J).2
  have J : ∑ i ∈ B, (g i)^2 = (#B:ℚ)*(1-T)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ L=>congrArg (fun x:ℚ=>(x-T)^2) (mem_filter.mp L).2
  have U : ∑ i ∈ A, g i = 0 := by
    simp [g,sum_sub_distrib,H]
  have V : ∑ i ∈ A, (g i)^2 = (∑ i ∈ A, (f i)^2) - (#A:ℚ)*T^2 := by
    simp only [g, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, H, sum_const, nsmul_eq_mul]
    ring
  have C := sqMean (A \ B) g
  rw [card_sdiff_of_subset K, Nat.cast_sub (card_le_card K)] at C
  have h := eq_sub_iff_add_eq.mpr (sum_sdiff (f:=g) K)
  have l := eq_sub_iff_add_eq.mpr (sum_sdiff (f:=fun i=>(g i)^2) K)
  rw [h,l,U,V,E,J] at C
  change (#B:ℚ)*(#A:ℚ)*(T-1)^2 ≤ ((#A:ℚ)-#B)*_
  linarith only [C]

end Potential

end

end Torus.Pencil.Arbor.Depth.Falcon
