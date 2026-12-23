import TorusFiveArborFalconPairs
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

theorem omits (O:2<p) (H:Feasible p (m+1) n z) (X:x<p^m) :
    #(palette (paint p m z) x)<p := by
  obtain ⟨α,β,N,Q⟩:=Torus.Chain.Canopy.Last.repeats H O X
  have E : #(palette (paint p m z) x) < #(univ : Finset F) := by
    refine lt_of_le_of_ne card_image_le ?_
    intro Y
    exact N ((card_image_iff.mp Y) (mem_univ β) (mem_univ α) Q)
  simpa only [card_univ,ZMod.card] using E

theorem weighted (O:7≤p) (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z)
    (U: #(colors m (paint p m z))≤b+2) :
    p^m ≤ p^b * Tangent.hits p m z := by
  apply (paths O (fun _ X=>omits (by omega) H X) (k:=0) (Or.inl rfl) U).trans
  apply Nat.mul_le_mul_left
  unfold light Tangent.hits tally points
  apply sum_le_sum
  intro x X
  apply Nat.add_le_add_right
  have E:=forced H K (mem_range.mp X)
  split_ifs <;>first|omega|tauto

theorem all (O:7≤p) (H:Feasible p (m+1) n z) (K:Prefix p (m+1) m z) :
    p^m ≤ p^(p-2) * Tangent.hits p m z := by
  apply weighted O H K
  have V:=card_le_univ (colors m (paint p m z))
  rw [ZMod.card] at V
  omega

end

end Torus.Pencil.Arbor.Depth.Falcon
