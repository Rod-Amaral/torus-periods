import TorusFiveArborFalconPins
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

theorem stepCost (X:x<p^m) :
    usage (m+1) g (put i x) ≤ usage m (sprig g i) x + feeOf (layout m g) i := by
  let V:=palette (sprig g i) x
  calc
    _ ≤ ∑ A ∈ V,(#(pins m (sprig g i) x A) + #(rays (layout m g) i A)) := by
      apply sum_le_sum
      intro A Y
      rw [← card_filter_add_card_filter_not (s:=pins (m+1) g (put i x) A) (p:=fun e=>e.1=0),add_comm]
      exact Nat.add_le_add (insideCost m g i A x) (topCost X Y)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (f:=fun A=> #(rays (layout m g) i A))
        (sub_colors (g:=sprig g i) X)) _

theorem noFee (K:∀ i, S i ⊆ P) (D:∀i, 2≤ #(S i)) (Y:∀i, #P≤ #(S i)) (i:F) :
    feeOf S i=0 := by
  apply sum_eq_zero
  intro A _
  rw [card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro ρ R
  have E := many K (mem_rays.mp R)
  have Z : Bleached S P = ∅ := by
    exact eq_empty_of_forall_notMem fun k M=>(Y k).not_gt (mem_bleached.mp M)
  rw [Z,erase_empty,card_empty] at E
  have V:2≤ #P := (D i).trans (card_le_card (K i))
  omega

omit [Fact p.Prime] in
theorem bounds (O:7≤p) (H:2≤k) (U:k≤p) :
    0 ≤ toll p k ∧ toll p k ≤ (p:ℚ) - k := by
  apply Potential.interval (by exact_mod_cast O) _ (by exact_mod_cast U)
  rcases H.eq_or_lt with E|E
  · left;exact_mod_cast E.symm
  right;exact_mod_cast (show 3≤k by omega)

end

end Torus.Pencil.Arbor.Depth.Falcon
