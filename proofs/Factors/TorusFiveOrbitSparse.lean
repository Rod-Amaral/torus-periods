import TorusFiveOrbitFocus
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.thick_lines (h:Board q p f) (thick:2<(pile f u).card) :
    q≤(rare p f u).card := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt thick)
  have su : i∈stripe f u := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  let m (L:Option P × P) := (ray f (stripe f u) L).card
  obtain ⟨L,_,peak⟩ := exists_max_image univ m univ_nonempty
  have pos : 0<m L := by
    have non : 0<m (atLabel f i none) := card_pos.mpr ⟨i,mem_filter.mpr ⟨su,rfl⟩⟩
    exact non.trans_le (peak _ (mem_univ _))
  have e := h.focus (c:=1) (by decide) thick L (b:=m L) (fun M => peak M (mem_univ _))
  simp only [mul_one] at e
  apply Nat.le_of_mul_le_mul_right _ pos
  unfold m at e ⊢
  omega

theorem Board.crowded (h:Board q p f) (thick:2≤(pile f u).card)
    (diff:L∉solo p f u) (many:q≤2*(ray f (stripe f u) L).card) :
    q≤5*(rare p f u).card := by
  let V := ray f (stripe f u) L
  let A := V.image fun i => xy p (f i)
  have incl : solo p f u ⊆ rare p f u := fun _ h => private_line h
  have le : A.card≤(rare p f u).card := (h.cross_labels thick diff).trans (card_le_card incl)
  have e := h.focus (c:=0) (by decide) thick L (b:=q+1) (h.on_row u)
  simp only [mul_zero,add_zero] at e
  have ub : q*V.card≤(rare p f u).card*(q+1)+(rare p f u).card*(q+1) :=
    e.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  change q≤2*V.card at many
  by_contra! no
  have m := Nat.mul_le_mul_left q many
  have v := Nat.mul_le_mul_right (q+1) (show 5*(rare p f u).card+1≤q from no)
  nlinarith only [ub,m,v]

noncomputable def exceptional (p:ℕ) [Fact p.Prime] (f:I→Point) (q:ℕ) [Fact q.Prime] :=
  univ.filter fun u:ZMod q => (pile f u).card<2 ∨ q≤5*(rare p f u).card

theorem Board.exceptional_le (h:Board q p f) (b:Test q p) (gap:2*q<p) (up:p≤4*q)
    (large:22≤q) : (exceptional p f q).card ≤ 2415 := by
  let R := exceptional p f q
  have calc1 (u:Q) (_:u∈univ) :
      q*(if u∈R then 1 else 0)+q*(pile f u).card ≤ q*2+7*(rare p f u).card := by
    by_cases v : 2<(pile f u).card
    · have l := Nat.mul_le_mul_left q (h.light b u)
      have := h.thick_lines v
      split <;> omega
    split
    next hu =>
      rcases (mem_filter.mp hu).2 with low|high
      · have := Nat.mul_le_mul_left q (show (pile f u).card≤1 by omega)
        omega
      have := Nat.mul_le_mul_left q (show (pile f u).card≤2 by omega)
      omega
    have := Nat.mul_le_mul_left q (show (pile f u).card≤2 by omega)
    omega
  have e := sum_le_sum calc1
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,
    ZMod.card,smul_eq_mul] at e
  have tot : ∑ u:Q,(pile f u).card=p+1 := by
    unfold pile
    rw [sum_card_fiberwise_eq_card_filter _ univ (fun i => low q (f i)),
      filter_true_of_mem (fun i _ => mem_univ _),(h.spectrum 0 0).1]
  rw [tot] at e
  have z : (∑ u:Q,if u∈R then 1 else 0 : ℕ)=R.card := by simp
  rw [z] at e
  have cost : ∑ u:Q,(rare p f u).card≤345*q := (h.rare_total b).trans (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Tree.prime q).pos
  change q*R.card≤_
  nlinarith only [cost,e,Nat.mul_le_mul_left q (show 2*q≤p+1 by omega)]

#print axioms Board.exceptional_le
end Torus.Bridge
