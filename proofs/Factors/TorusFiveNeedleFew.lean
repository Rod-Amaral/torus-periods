import TorusFiveNeedleThree
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.debt_le (h:Board q p f) (b:Test q p)
    (three:∀ i, copies p f i ≤ 3) (u:Q) :
    debt p f u ≤ 12*q := by
  have cmp := sum_le_card_nsmul (stripe f u) (copies p f) 3 (fun i _ => three i)
  rw [smul_eq_mul] at cmp
  unfold debt
  apply cmp.trans
  have := h.strip_bound b u
  omega

theorem Board.few (h:Board q p f) (b:Test q p)
    (large:10^14≤q) (gap:2*q<p) (up:p≤4*q) (three:∀ i, copies p f i≤3) :
    2000*(danger p f q).card ≤ q := by
  have step (u) (hu:u∈risky p f q) : 1000000≤(solo p f u).card := by
    have e := (mem_filter.mp hu).2
    have g := e.trans (Nat.mul_le_mul_left _ (h.debt_le b three u))
    by_contra! no
    have k := Nat.pow_le_pow_left (le_of_lt no) 2
    have d := Nat.mul_le_mul_right q k
    have gt := Nat.mul_le_mul_left q large
    have := h.odd
    nlinarith only [d,gt,g,show 0<q by omega]
  have pay := sum_le_sum step
  rw [sum_const,smul_eq_mul] at pay
  have hi := (pay.trans (sum_le_sum_of_subset (subset_univ _))).trans (h.line_total b)
  have := h.danger_le b gap
  omega

noncomputable def dense (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) (d:ℕ) :=
  univ.filter fun L:Option (ZMod p) × ZMod p => q ≤ d*(ray f (stripe f u) L).card

theorem Board.dense_le (h:Board q p f) (b:Test q p) (up:p≤4*q)
    (three:∀ i, copies p f i≤3) (u:Q) (d:ℕ) :
    (dense p f u d).card ≤ d^2*64 := by
  have bound : ∑ L:Option P × P, (ray f (stripe f u) L).card^2 ≤ 64*q^2 := by
    apply (second p (stripe f u) f).trans
    apply (Nat.add_le_add (Nat.pow_le_pow_left (h.strip_bound b u) 2)
      (Nat.mul_le_mul up (h.debt_le b three u))).trans
    exact le_of_eq (by ring)
  have w := sum_le_sum (s:=dense p f u d) fun L hL => Nat.pow_le_pow_left
    (show q ≤ d*(ray f (stripe f u) L).card from (mem_filter.mp hL).2) 2
  simp only [mul_pow,sum_const,smul_eq_mul,←mul_sum] at w
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Tree.prime q).pos (n:=2))
  rw [mul_assoc]
  exact w.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans bound))

noncomputable def selected (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  dense p f u 4 ∪ (danger p f q).biUnion fun v => dense p f v 2

theorem Board.scarce (h:Board q p f) (b:Test q p)
    (large:10^14≤q) (gap:2*q<p) (up:p≤4*q) (three:∀ i, copies p f i≤3) (u:Q) :
    6*(selected p f u).card+10<q := by
  have size := h.few b large gap up three
  have le := (card_biUnion_le (s:=danger p f q) (t:=fun v => dense p f v 2)).trans
    (sum_le_sum (s:=danger p f q) (fun v _ => h.dense_le b up three v 2))
  rw [sum_const,smul_eq_mul] at le
  have total := (card_union_le (dense p f u 4) ((danger p f q).biUnion fun v => dense p f v 2)).trans
    (Nat.add_le_add (h.dense_le b up three u 4) le)
  unfold selected
  norm_num at total
  omega

#print axioms Board.scarce
end Torus.Bridge
