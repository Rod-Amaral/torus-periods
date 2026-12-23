import TorusFiveArborClusterTally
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

theorem compare (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z):
    (p-1)*(singles p (m+1) z).card≤
    (p-1)*(deep p (m+1) z).card+p^2*(blocks p m z).card:=by
  induction m generalizing z with
  | zero=>
    by_cases U:solid p 0 z 0
    · have C:(blocks p 0 z).card=1:=by unfold blocks;rw [card_filter,pow_zero,range_one,sum_singleton,ite_eq_left U]
      rw [C,mul_one]
      apply le_trans _ (Nat.le_add_left _ _)
      rw [sq]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (by simpa using upper_singles (m:=1) (p:=p) (z:=z))
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x X
    obtain ⟨Y,Q⟩:=mem_filter.mp X
    exact mem_filter.mpr ⟨Y,base H K (mem_range.mp Y) Q U⟩
  | succ m ih=>
    by_cases D:∀i:F,∃l:F,l≠i ∧ 2≤(layout (m+1) (paint p (m+2) z) l).card
    · apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (deep_step H K D)) _)
      rw [singles_step,blocks_step,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
      exact sum_le_sum (fun i _=>ih ((H.raise_height (Nat.le_succ n)).restrict i) (K.down H.lip i))
    push Not at D
    obtain ⟨i,U⟩:=D
    apply le_trans _ (Nat.le_add_left _ _)
    have B:=multiple (i:=i) (m:=m) (z:=z) (fun l L=>by have:=U l L;omega)
    apply le_trans (Nat.mul_le_mul_left _ upper_singles)
    rw [show m+1+1=m+2 by omega,pow_add _ m 2,mul_comm (p^m) (p^2),mul_left_comm (p-1)]
    exact Nat.mul_le_mul_left _ B

end Torus.Pencil.Arbor.Depth.Cluster
