import TorusFiveNeedleForeign
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.prelim (h:Board q p f) (b:Test q p)
    (large:10^11≤q) (gap:2*q<p) (up:p≤4*q) :
    16*(danger p f q).card ≤ q := by
  apply (Nat.mul_le_mul_left 16 (h.danger_le b gap)).trans
  by_contra! no
  have sm := Nat.pow_lt_pow_left no (by decide : 3≠0)
  rw [mul_pow,mul_pow] at sm
  have r := (h.risky_cube b).trans (Nat.mul_le_mul_left 32
    (Nat.pow_le_pow_left (show 38*p+6≤153*q by omega) 2))
  have g : 82843140096*q^2 < q^3 := by
    rw [pow_succ' q 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (Tree.prime q).pos)
  nlinarith only [r,g,sm]

theorem Board.exports (h:Board q p f) (b:Test q p) (u:Q) :
    (exported p f u).card ≤ (danger p f q).card*(4*q) := by
  have cmp := sum_le_card_nsmul (danger p f q) (fun v => (stripe f v).card) (4*q)
    (fun v _ => h.strip_bound b v)
  unfold stripe at cmp
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun j => low q (f j)),smul_eq_mul] at cmp
  exact le_trans (card_le_card (filter_subset_filter _ (subset_univ (foreignRow f u)))) cmp

theorem Board.three (h:Board q p f) (b:Test q p)
    (large:10^11≤q) (gap:2*q<p) (up:p≤4*q) (i:I) :
    copies p f i ≤ 3 := by
  by_contra! mult
  let u := low q (f i)
  have e := sum_le_sum (s:=univ) (fun t _ =>
    h.directions (by omega) (hit_at (p:=p) f i t) rfl mult)
  have sub : exported p f u ⊆ foreignRow f u := filter_subset _ _
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,h.foreign_total i (Subset.refl _),
    h.foreign_total i sub,sum_const,sum_const,card_univ,Fintype.card_option,ZMod.card,
    smul_eq_mul,smul_eq_mul] at e
  have total : (stripe f u).card+(foreignRow f u).card=q*(p+1) := by
    unfold stripe foreignRow
    rw [card_filter_add_card_filter_not,card_univ,h.size]
  have low : (foreignRow f u).card+q*4≥q*(p+1) := by
    have := h.strip_bound b u
    omega
  have hi := h.exports b u
  have a := Nat.mul_le_mul_right q (h.prelim b large gap up)
  have d := Nat.mul_lt_mul_of_pos_left gap (Tree.prime q).pos
  nlinarith only [e,Nat.mul_le_mul_left q low,hi,a,d]

#print axioms Board.three
end Torus.Bridge
