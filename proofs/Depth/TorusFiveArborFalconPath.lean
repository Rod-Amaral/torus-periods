import TorusFiveArborFalconPay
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

def openGroup (m:ℕ) (g:ℕ→F→F) (k x:ℕ) : Prop :=
  usage m g x + k + #(palette g x) < p

def light (m:ℕ) (g:ℕ→F→F) (k:ℕ) := tally m g (openGroup m g k)

theorem baseGroup (O:7≤p) (R: #(palette g 0) < p)
    (Q:k=0 ∨ (k:ℚ)<toll p #(colors 0 g)) :
    1 ≤ light 0 g k := by
  have E : colors 0 g = palette g 0 := by
    ext A
    simp [mem_colors,palette]
  have V : usage 0 g 0=0 := by simp [usage,pins]
  by_cases D:2≤ #(palette g 0)
  · have U : openGroup 0 g k 0 := by
      unfold openGroup
      rw [V,zero_add]
      rcases Q with rfl|Q
      · simpa using R
      rw [E] at Q
      have W := lt_of_lt_of_le Q (bounds O D R.le).2
      exact_mod_cast (show (k:ℚ) + #(palette g 0)<p by linarith)
    simp [light,tally,points,U]
  have M : ¬Torus.Tree.Active (g 0) := by
    rintro ⟨α,β,N⟩
    exact N (card_le_one.mp (by omega: #(palette g 0)≤1) _
      (mem_image_of_mem _ (mem_univ α)) _ (mem_image_of_mem _ (mem_univ β)))
  simp only [light,tally,points,M,not_false_eq_true,pow_zero,range_one,sum_singleton,ite_true]
  omega

theorem descend (i:F) (m k:ℕ) (g:ℕ→F→F) :
    light m (sprig g i) (k+feeOf (layout m g) i) ≤ row m g (openGroup (m+1) g k) i := by
  apply carry
  intro x X U
  have E:=stepCost (g:=g) (i:=i) X
  unfold openGroup at U ⊢
  change usage m (sprig g i) x + (k+feeOf (layout m g) i) + #(palette g (put i x)) < p at U
  omega

end

end Torus.Pencil.Arbor.Depth.Falcon
