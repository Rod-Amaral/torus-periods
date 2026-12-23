import TorusFiveOrbitSparse
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

theorem Board.flag (h:Board q p f) (diff:L∉solo p f u)
    (many:q≤2*(ray f (stripe f u) L).card) : u∈exceptional p f q := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases lt_or_ge (pile f u).card 2 with sm|ge
  · exact .inl sm
  exact .inr (h.crowded ge diff many)

noncomputable def spent (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  (foreignRow f u).filter fun j => low q (f j)∈exceptional p f q

theorem Board.directions2 (h:Board q p f) (large:8≤q)
    (hit:i∈ray f univ L) (at_u:low q (f i)=u) (mult:4≤copies p f i) :
    q*((ray f (foreignRow f u) L).card + 3) ≤
      q*q+8*(ray f (spent p f u) L).card := by
  have e := away_sum f u L
  have ge := h.on_label hit at_u
  by_cases many : q+1<(ray f univ L).card
  · obtain ⟨v,_,diff,eq⟩ := h.partner hit at_u many
    have val := h.on_row v L
    rw [eq]
    by_cases big : q≤2*(ray f (stripe f v) L).card
    · have r := h.flag diff big
      have sub : ray f (stripe f v) L ⊆ ray f (spent p f u) L := by
        intro j hj
        have g := (mem_filter.mp (mem_filter.mp hj).1).2
        rw [←eq] at hj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hj).1,g.symm ▸ r⟩,(mem_filter.mp hj).2⟩
      have b := card_le_card sub
      nlinarith
    exact (Nat.mul_le_mul_left q (show (ray f (stripe f v) L).card + 3≤q by omega)).trans
      (Nat.le_add_right _ _)
  exact (Nat.mul_le_mul_left q (show (ray f (foreignRow f u) L).card + 3≤q by omega)).trans
    (Nat.le_add_right _ _)

theorem Board.exports2 (h:Board q p f) (b:Test q p) (u:Q) :
    (spent p f u).card ≤ (exceptional p f q).card*(4*q) := by
  have cmp := sum_le_card_nsmul (exceptional p f q) (fun v => (stripe f v).card) (4*q)
    (fun v _ => h.strip_bound b v)
  unfold stripe at cmp
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun j => low q (f j)),smul_eq_mul] at cmp
  exact le_trans (card_le_card (filter_subset_filter _ (subset_univ (foreignRow f u)))) cmp

theorem Board.three2 (h:Board q p f) (b:Test q p)
    (large:40000≤q) (gap:2*q<p) (up:p≤4*q) (i:I) :
    copies p f i ≤ 3 := by
  by_contra! mult
  let u := low q (f i)
  have e := sum_le_sum (s:=univ) (fun t _ =>
    h.directions2 (by omega) (hit_at (p:=p) f i t) rfl mult)
  have sub : spent p f u ⊆ foreignRow f u := filter_subset _ _
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,h.foreign_total i (Subset.refl _),
    h.foreign_total i sub,sum_const,sum_const,card_univ,Fintype.card_option,ZMod.card,
    smul_eq_mul,smul_eq_mul] at e
  have total : (stripe f u).card+(foreignRow f u).card=q*(p+1) := by
    unfold stripe foreignRow
    rw [card_filter_add_card_filter_not,card_univ,h.size]
  have low : (foreignRow f u).card+q*4≥q*(p+1) := by
    have := h.strip_bound b u
    omega
  have hi := h.exports2 b u
  have a := Nat.mul_le_mul_right q (show 16*(exceptional p f q).card≤q by have := h.exceptional_le b gap up (by omega);omega)
  have d := Nat.mul_lt_mul_of_pos_left gap (Tree.prime q).pos
  nlinarith only [e,Nat.mul_le_mul_left q low,hi,a,d]


#print axioms Board.three2
end Torus.Bridge
