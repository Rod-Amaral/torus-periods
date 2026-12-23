import TorusFiveCrossInvert
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

local notation "T" => ZMod 3
local notation "Short" => p+2*(3^(k+2)/p)<4*q
variable {F G H:ZMod p→I} {t:ZMod q}

theorem three_sizes (a b c d:ℕ) (u:a+b≤d) (v:b+c≤d) (w:c+a≤d) :
    8*(a*(b*c))≤d^3 := by
  refine le_trans (b:=(a+b)*(b+c)*(c+a)) ?_ ?_
  · zify
    linarith only [mul_nonneg (Int.natCast_nonneg a) (sq_nonneg ((b:ℤ)-c)),
      mul_nonneg (Int.natCast_nonneg b) (sq_nonneg ((c:ℤ)-a)),
      mul_nonneg (Int.natCast_nonneg c) (sq_nonneg ((a:ℤ)-b))]
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul u v) w

variable (h:Stage 3 (k+2) q p f)
include h

theorem Stage.triangle (short:Short) (near:p≤3*q) (cheap:3^(k+1)<3*p) (high:7*3^k<3*p) :
    48*q≤16*p+(p-2*q)^3 := by
  have E:∀m ∈ sharedByAll p f,
      ∃L ∈ uniqueTo p f 0 ×ˢ (uniqueTo p f 1 ×ˢ uniqueTo p f 2), painted q f m L :=
    fun m e=>h.paint short near cheap high e
  choose! g a b using E
  have t:(sharedByAll p f).card≤
      (uniqueTo p f 0 ×ˢ (uniqueTo p f 1 ×ˢ uniqueTo p f 2)).card:=
    card_le_card_of_injOn g (fun m e=>a m e) (by
      intro m hm n hn w
      exact h.invert short (b m hm) (by rw [w];exact b n hn))
  rw [card_product,card_product] at t
  have r:=three_sizes _ _ _ (p-2*q)
    (h.small_sum (x:=0) (y:=1) (z:=2) (by decide) (by decide) (by decide))
    (h.small_sum (x:=1) (y:=2) (z:=0) (by decide) (by decide) (by decide))
    (h.small_sum (x:=2) (y:=0) (z:=1) (by decide) (by decide) (by decide))
  have := h.many_shared
  omega

#print axioms Stage.triangle

end
end Torus.Transversal
