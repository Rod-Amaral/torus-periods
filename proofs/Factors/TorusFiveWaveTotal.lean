import TorusFiveWaveRows
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

theorem pointwise (f:I→Point) (L:Option P × P) :
    q^2*(∑ u:Q, if L∈solo p f u then 1 else 0) + 4*q*(ray f univ L).card ≤
      2*q^2 + 2*(ray f univ L).card^2 + 2*∑ u:Q, (ray f (stripe f u) L).card^2 := by
  rw [sum_boole,Nat.cast_id]
  by_cases a : ∃ u:Q, L∈solo p f u
  · obtain ⟨u,hu⟩ := a
    have le := single_le_sum (f:=fun u:Q => (ray f (stripe f u) L).card^2)
      (fun _ _ => Nat.zero_le _) (mem_univ u)
    rw [solo_point hu] at le
    apply (Nat.add_le_add_right
      (Nat.mul_le_mul_left (q^2) (solo_unique (q:=q) (f:=f) (L:=L))) _).trans
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _)
    zify
    nlinarith [sq_nonneg ((q:ℤ)-2*(ray f univ L).card)]
  push Not at a
  rw [eq_empty_iff_forall_notMem.mpr
    (show ∀ u, u∉(univ.filter fun u:Q => L∈solo p f u) from fun u e => a u (mem_filter.mp e).2),
    card_empty,mul_zero,zero_add]
  apply le_add_right
  zify
  nlinarith [sq_nonneg ((q:ℤ)-(ray f univ L).card)]

theorem Board.line_total (h:Board q p f) (b:Test q p) :
    ∑ u:Q, (solo p f u).card ≤ 38*p+6 := by
  have cmp := sum_le_sum (s:=univ) (fun L _ => pointwise (q:=q) (p:=p) f L)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_comm,ray_sum,sum_add_distrib,
    sum_add_distrib,sum_const,card_univ,card_univ,Fintype.card_prod,Fintype.card_option,
    ZMod.card,smul_eq_mul,←mul_sum,←mul_sum,h.size] at cmp
  have count (u:Q) : ∑ L:Option P × P, (if L∈solo p f u then 1 else 0 : ℕ) =
      (solo p f u).card := by simp
  simp only [count] at cmp
  have st := (second p univ f).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (h.energy b)) _)
  rw [card_univ,h.size] at st
  have rr := h.second_rows b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Tree.prime q).pos (n:=2))
  nlinarith only [cmp,st,rr]

#print axioms Board.line_total
end Torus.Bridge
