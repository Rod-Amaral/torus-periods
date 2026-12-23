import TorusFiveArborFalconSum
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

def toll (p k : ℕ) := Potential.weight p k

theorem chooseLower (O:7≤p) (K:∀ i, S i ⊆ P) (D:∀i, 2≤ #(S i))
    (W:∃i, #(S i)< #P) :
    ∃i, #(S i)< #P ∧ (feeOf S i:ℚ) + toll p #P < toll p #(S i) := by
  obtain ⟨l,L⟩:=W
  have K₁ : ∀ i, #(S i) ≤ #P := fun i=>card_le_card (K i)
  have Z : 3 ≤ #P := by have:=D l;omega
  have J : (0:ℚ)<p := by exact_mod_cast (prime p).pos
  let T : ℚ := size S / (p:ℚ)
  have M : (size S:ℚ)=(p:ℚ)*T := (mul_div_cancel₀ _ J.ne').symm
  have H : 2 ≤ T := by
    apply le_of_mul_le_mul_left _ J
    rw [← M]
    have V : p*2 ≤ size S := by
      simpa [size,ZMod.card] using
        (sum_le_sum (s:=univ) (f:=fun _:F=>2) (g:=fun i=> #(S i)) (fun i _=>D i))
    exact_mod_cast V
  have Y : T < #P := by
    apply lt_of_mul_lt_mul_left _ J.le
    rw [← M]
    have V : size S < p * #P := by
      simpa [size,ZMod.card] using
        (sum_lt_sum (s:=univ) (f:=fun i=> #(S i)) (g:=fun _:F=> #P)
          (fun i _=>K₁ i) ⟨l,mem_univ _,L⟩)
    exact_mod_cast V
  have B := upper O K H Y.le M
  obtain ⟨c,d,C₀,E⟩:=Potential.affine (by exact_mod_cast O : (7:ℚ)≤p) H Y
    (by exact_mod_cast Z)
  by_contra! R
  have G (i:F) : c + d*(#(S i):ℚ) ≤ (feeOf S i:ℚ) + toll p #P := by
    apply le_trans (E _ ?_)
    · rcases (K₁ i).eq_or_lt with A|A
      · rw [A]
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact R i A
    rcases (D i).eq_or_lt with U|U
    · left;exact_mod_cast U.symm
    right;exact_mod_cast (show 3≤ #(S i) by omega)
  have V := sum_le_sum (s:=univ) (fun i _=>G i)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    ZMod.card,nsmul_eq_mul,nsmul_eq_mul,←mul_sum,←Nat.cast_sum,
    show (∑i, #(S i))=size S by rfl, M] at V
  unfold toll at V
  linarith only [V,B,mul_lt_mul_of_pos_left C₀ J]

end

end Torus.Pencil.Arbor.Depth.Falcon
