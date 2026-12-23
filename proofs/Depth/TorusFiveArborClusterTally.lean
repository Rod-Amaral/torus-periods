import TorusFiveArborClusterBlock
namespace Torus.Pencil.Arbor.Depth.Cluster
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
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
local notation "V5"=>ZMod 5
variable {G:ℕ→ZMod 5→ZMod 5}
variable {q₁ q₂ : ℕ→Prop}
open Torus.Pencil.Arbor.Depth.Tangent

theorem singles_step : (singles p (m+1) z).card=∑i:F,(singles p m (child z i)).card:=by
  simp only [singles,card_filter]
  rw [sum_digits]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  rw [show paint p (m+1) z (put i x)=paint p m (child z i) x from funext (paint_put m x i)]

theorem blocks_step : (blocks p (m+1) z).card=∑i:F,(blocks p m (child z i)).card:=by
  simp only [blocks,card_filter]
  rw [sum_digits]
  simp only [solid_put]

theorem deep_step (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (D:∀i:F,∃l:F,l≠i ∧ 2≤(layout m (paint p (m+1) z) l).card):
    (∑i:F,(deep p m (child z i)).card)≤(deep p (m+1) z).card:=by
  simp only [deep,card_filter]
  rw [sum_digits]
  apply sum_le_sum
  intro i _
  obtain ⟨l,L,V⟩:=D i
  apply sum_le_sum
  intro x X
  split
  next W=>rw [ite_eq_left (climbs H K (mem_range.mp X) W L V)]
  exact Nat.zero_le _

theorem upper_singles : (singles p m z).card≤p^m:=(card_le_card (filter_subset _ _)).trans (by simp)

theorem multiple (N:∀l:F,l≠i → (layout (m+1) (paint p (m+2) z) l).card≤1):
    (p-1)*p^m≤(blocks p (m+1) z).card:=by
  rw [blocks_step]
  calc
    _ = ∑_l∈univ.erase i,p^m:=by simp [card_erase_of_mem,ZMod.card]
    _ ≤ ∑l∈univ.erase i,(blocks p m (child z l)).card:=by
      apply sum_le_sum
      intro l L
      have W:=N l (mem_erase.mp L).1
      unfold blocks
      rw [filter_true_of_mem (by exact fun _ X=>whole W (mem_range.mp X)),card_range]
    _ ≤ _:=sum_le_sum_of_subset (subset_univ _)

end Torus.Pencil.Arbor.Depth.Cluster
