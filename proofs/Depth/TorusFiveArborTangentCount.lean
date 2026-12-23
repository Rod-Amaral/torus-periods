import TorusFiveArborTangentTriangle
namespace Torus.Pencil.Arbor.Depth.Tangent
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

noncomputable def points (g:ℕ→F→F) (q₁:ℕ→Prop) (x:ℕ):ℕ:=
  (if q₁ x then 1 else 0)+(if ¬Torus.Tree.Active (g x) then p else 0)

noncomputable def tally (m:ℕ) (g:ℕ→F→F) (q₁:ℕ→Prop):ℕ:=
  ∑x∈range (p^m),points g q₁ x

noncomputable def row (m:ℕ) (g:ℕ→F→F) (q₁:ℕ→Prop) (i:F):ℕ:=
  ∑x∈range (p^m),points g q₁ (put i x)

theorem by_row : tally (m+1) g q₁ = ∑i:F,row m g q₁ i:=sum_digits p m _

theorem only (i:F):row m g q₁ i≤tally (m+1) g q₁:=by
  rw [by_row]
  exact single_le_sum (f:=row m g q₁) (fun _ _=>Nat.zero_le _) (mem_univ i)

omit [Fact p.Prime] in
theorem carry (Y:∀x<p^m,q₁ x → q₂ (put i x)):
    tally m (sprig g i) q₁≤row m g q₂ i:=by
  apply sum_le_sum
  intro x X
  have E:=Y x (mem_range.mp X)
  unfold points
  apply Nat.add_le_add_right
  split_ifs <;>first|omega|tauto

theorem flat (L:(layout m g i).card≤1):
    p^(m+1)≤tally (m+1) g q₁:=by
  apply le_trans _ (only i)
  rw [show p^(m+1)=∑_x∈range (p^m),p by simp [pow_succ]]
  apply sum_le_sum
  intro x X
  have N:¬Torus.Tree.Active (g (put i x)):=by
    rintro ⟨α,β,V⟩
    exact V (card_le_one.mp L _ (present (mem_range.mp X) (sprig g i) α) _
        (present (mem_range.mp X) (sprig g i) β))
  unfold points
  rw [ite_eq_left N]
  exact Nat.le_add_left _ _

theorem loss_budget (D:∀i:F,2≤(layout m g i).card) (B:marked m g i):
    3≤(colors (m+1) g).card:=by
  obtain ⟨A,r,R⟩:=private_line B
  have L:=many shrinks R
  have U:2≤(colors (m+1) g).card:=(D i).trans (card_le_card (shrinks i))
  obtain ⟨j,J⟩:=card_pos.mp (by omega:0<((Bleached (layout m g) (colors (m+1) g)).erase i).card)
  exact lt_of_le_of_lt (D j) (mem_bleached.mp (mem_erase.mp J).2)

end Torus.Pencil.Arbor.Depth.Tangent
