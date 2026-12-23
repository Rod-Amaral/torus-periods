import TorusFiveNeedlePeriod
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

noncomputable def rare (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  univ.filter fun L:Option (ZMod p) × ZMod p =>
    (ray f (stripe f u) L).Nonempty ∧ (L∈solo p f u ∨ q+1<(ray f univ L).card)

omit [Fact q.Prime] in
theorem private_line (a:L∈solo p f u) : L∈rare p f u := by
  refine mem_filter.mpr ⟨mem_univ _,?_,.inl a⟩
  rw [solo_point a]
  exact (mem_filter.mp a).2.1

theorem Board.rare_bound (h:Board q p f) (L:Option P × P) :
    q^2*(∑ u:Q,if L∈rare p f u then 1 else 0 : ℕ) ≤
      q^2*(∑ u:Q,if L∈solo p f u then 1 else 0 : ℕ) +
      4*∑ u:Q, (ray f (stripe f u) L).card^2 := by
  by_cases many : q+1 < (ray f univ L).card
  · obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
    let u := low q (f i)
    obtain ⟨v,vu,_,eq⟩ := h.partner hi rfl many
    have le : (univ.filter fun w:Q => L∈rare p f w)⊆{u,v} := by
      intro w hw
      obtain ⟨j,hj⟩ := (mem_filter.mp (mem_filter.mp hw).2).2.1
      have l := (mem_filter.mp (mem_filter.mp hj).1).2
      by_cases e:w=u
      · simp [e]
      have r : j∈ray f (foreignRow f u) L :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun d => e (l.symm.trans d)⟩,(mem_filter.mp hj).2⟩
      rw [eq] at r
      exact mem_insert.mpr (.inr (mem_singleton.mpr (l.symm.trans (mem_filter.mp (mem_filter.mp r).1).2)))
    have ne : u≠v := Ne.symm vu
    have ub := (card_le_card le).trans_eq (card_pair ne)
    rw [sum_boole,Nat.cast_id]
    apply (Nat.mul_le_mul_left (q^2) ub).trans
    apply le_trans _ (Nat.le_add_left _ _)
    have a := away_sum f u L
    rw [eq] at a
    have sub := sum_le_sum_of_subset (f:=fun t:Q => (ray f (stripe f t) L).card^2)
      (subset_univ ({u,v}:Finset Q))
    rw [sum_pair ne] at sub
    apply (le_trans _ (Nat.mul_le_mul_left 4 sub))
    have less : q≤(ray f (stripe f u) L).card+(ray f (stripe f v) L).card := by omega
    nlinarith [Nat.pow_le_pow_left less 2,
      sq_nonneg (((ray f (stripe f u) L).card:ℤ)-(ray f (stripe f v) L).card)]
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) (Nat.le_add_right _ _)
  intro w _
  split
  next hw =>
    have e := (mem_filter.mp hw).2.2.resolve_right many
    rw [ite_eq_left e]
  exact Nat.zero_le _

theorem Board.rare_total (h:Board q p f) (b:Test q p) :
    ∑ u:Q, (rare p f u).card ≤ 86*p+22 := by
  have cmp := sum_le_sum (s:=univ) (fun L _ => h.rare_bound L)
  rw [←mul_sum,sum_comm,sum_add_distrib,←mul_sum,←mul_sum] at cmp
  rw [sum_comm (f:=fun L:Option P × P => fun u:Q => if L∈solo p f u then (1:ℕ) else 0)] at cmp
  have r (u:Q) : (∑ L:Option P × P, if L∈rare p f u then 1 else 0 : ℕ)=(rare p f u).card := by simp
  have s (u:Q) : (∑ L:Option P × P, if L∈solo p f u then 1 else 0 : ℕ)=(solo p f u).card := by simp
  simp only [r,s] at cmp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Tree.prime q).pos (n:=2))
  refine cmp.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ (h.line_total b))
    (Nat.mul_le_mul_left _ (h.second_rows b))).trans ?_)
  exact le_of_eq (by ring)

#print axioms Board.rare_total
end Torus.Bridge
