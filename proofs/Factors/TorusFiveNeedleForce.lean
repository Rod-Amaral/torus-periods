import TorusFiveNeedleBill
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.abundant (h:Board q p f) (three:∀ i, copies p f i≤3) (thick:2<(pile f u).card) :
    q≤6*(selected p f u).card+4 := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt thick)
  have su : i∈stripe f u := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  let m (L:Option P × P) := (ray f (stripe f u) L).card
  obtain ⟨L,_,peak⟩ := exists_max_image univ m univ_nonempty
  have pos : 0<m L := by
    have non : 0<m (atLabel f i none) := card_pos.mpr ⟨i,mem_filter.mpr ⟨su,rfl⟩⟩
    exact non.trans_le (peak _ (mem_univ _))
  let J := (selected p f u).erase L
  let V := ray f (stripe f u) L
  have hit (k) (hk:k∈V) : q≤2*(∑ M∈J,contribution f u k M)+4 :=
    h.more thick (mem_filter.mp (mem_filter.mp hk).1).2 L
  have e := sum_le_sum hit
  rw [sum_const,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,smul_eq_mul,sum_comm] at e
  have le : (∑ M∈J, ∑ k∈V, contribution f u k M) ≤ (selected p f u).card*(3*m L) := by
    have d := sum_le_card_nsmul J (fun M => ∑ k∈V, contribution f u k M) (3*m L)
      (fun M hM => (subtotal three u (mem_erase.mp hM).1).trans
        (Nat.mul_le_mul_left 3 (peak M (mem_univ _))))
    rw [smul_eq_mul] at d
    exact d.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))
  change m L*q ≤ 2*(∑ M∈J, ∑ k∈V, contribution f u k M)+m L*4 at e
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [e,le]

theorem Board.contradiction (h:Board q p f) (large:10^14≤q) (gap:2*q<p) (up:p≤4*q) : False := by
  have b := test_mid (by omega) gap.le up
  have three := h.three b (by omega) gap up
  have light (u:Q) (_:u∈univ) : (pile f u).card≤2 := by
    by_contra! thick
    have a := h.abundant three thick
    have d := h.scarce b large gap up three u
    omega
  have count := sum_le_sum light
  unfold pile at count
  rw [sum_card_fiberwise_eq_card_filter _ univ (fun i => low q (f i)),
    filter_true_of_mem (fun i _ => mem_univ _),(h.spectrum 0 0).1,sum_const,card_univ,
    ZMod.card,smul_eq_mul] at count
  omega

#print axioms Board.contradiction
end Torus.Bridge
