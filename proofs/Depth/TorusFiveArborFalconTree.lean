import TorusFiveArborFalconPath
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

theorem paths (O:7≤p) (R:∀x<p^m, #(palette g x)<p)
    (Q:k=0 ∨ (k:ℚ)<toll p #(colors m g)) (U: #(colors m g)≤b+2) :
    p^m ≤ p^b * light m g k := by
  induction m generalizing g k b with
  | zero =>
    rw [pow_zero]
    exact (baseGroup O (R 0 (by simp)) Q).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (prime p).pos))
  | succ m ih =>
    have step (i:F) (d:ℕ) (V: #(layout m g i)≤d+2)
        (K:k+feeOf (layout m g) i=0 ∨
          ((k+feeOf (layout m g) i:ℕ):ℚ)<toll p #(layout m g i)) :
        p^m ≤ p^d * row m g (openGroup (m+1) g k) i :=
      (ih (g:=sprig g i) (fun _ X=>R _ (put_lt i X)) K V).trans
        (Nat.mul_le_mul_left _ (descend i m k g))
    by_cases D:∀i:F,2≤ #(layout m g i)
    · by_cases T:∀i:F, #(colors (m+1) g)≤ #(layout m g i)
      · rw [light,by_row,mul_sum,show p^(m+1)=∑_i:F,p^m by simp [pow_succ',ZMod.card]]
        apply sum_le_sum
        intro i _
        have J := (card_le_card (shrinks (m:=m) (g:=g) i)).antisymm (T i)
        apply step i b (by omega)
        rw [noFee shrinks D T i,add_zero,J]
        exact Q
      push Not at T
      obtain ⟨i,I,M⟩:=chooseLower O shrinks D T
      have A : 2 ≤ #(colors (m+1) g):=(D i).trans I.le
      have B := card_le_univ (colors (m+1) g)
      rw [ZMod.card] at B
      have W : (k:ℚ)≤toll p #(colors (m+1) g) := by
        rcases Q with rfl|Q
        · simpa only [Nat.cast_zero] using (bounds O A B).1
        exact Q.le
      cases b with
      | zero => have:=D i;omega
      | succ b =>
        have G := step i b (by omega) (.inr (by rw [Nat.cast_add];linarith only [W,M]))
        rw [pow_succ',pow_succ' _ b,mul_assoc]
        exact Nat.mul_le_mul_left p (G.trans (Nat.mul_le_mul_left _ (only i)))
    push Not at D
    obtain ⟨i,I⟩:=D
    exact (flat (i:=i) (g:=g) (q₁:=openGroup (m+1) g k) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (prime p).pos))

end

end Torus.Pencil.Arbor.Depth.Falcon
