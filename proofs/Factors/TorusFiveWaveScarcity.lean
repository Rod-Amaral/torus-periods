import TorusFiveWaveCube
import TorusFiveWaveMark
import TorusFiveWaveTotal
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

theorem Board.excess (h:Board q p f) (b:Test q p) (u:Q) :
    4*q^2*((pile f u).card-2)^3 ≤ (solo p f u).card^2*debt p f u := by
  by_cases large : 2<(pile f u).card
  · have m := h.double_mark u large
    have le := row_pairs (p:=p) f u
    apply le_trans _ (Nat.mul_le_mul_right _ m)
    rw [mul_assoc 2]
    apply le_trans _ (Nat.mul_le_mul_left 2 le)
    rw [h.census 0]
    change 4*q^2*((pile f u).card-2)^3 ≤ 2*(q*(pile f u).card)^2
    have up := h.light b u
    have e : (pile f u).card = 3 ∨ (pile f u).card = 4 := by omega
    rcases e with e|e <;> rw [e] <;> norm_num <;> nlinarith
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt large)]
  simp

theorem Board.scarcity (h:Board q p f) (b:Test q p) :
    (p+1-2*q)^3 ≤ 2*(38*p+6)^2 := by
  have cmp := cubic_total (fun u:Q => (pile f u).card-2)
    (fun u:Q => (solo p f u).card) (debt p f) (4*q^2) (h.excess b)
  rw [total_debt] at cmp
  have cnt : p+1-2*q ≤ ∑ u:Q, ((pile f u).card-2) := by
    have w := sum_le_sum (s:=(univ:Finset Q)) (fun u _ => show
      (pile f u).card ≤ ((pile f u).card-2)+2 by omega)
    rw [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at w
    unfold pile at w ⊢
    rw [sum_card_fiberwise_eq_card_filter _ univ (fun i => low q (f i)),
      filter_true_of_mem (fun i _ => mem_univ _),(h.spectrum 0 0).1] at w
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*q^2 from
    Nat.mul_pos (by decide) (Nat.pow_pos (Tree.prime q).pos))
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cnt 3)).trans
  apply cmp.trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (h.line_total b) 2) (h.energy b)).trans
  exact le_of_eq (by ring)

#print axioms Board.scarcity
end Torus.Bridge
