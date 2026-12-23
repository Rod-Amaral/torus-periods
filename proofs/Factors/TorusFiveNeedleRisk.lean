import TorusFiveNeedleTriad
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

noncomputable def risky (p:ℕ) [Fact p.Prime] (f:I→Point) (q:ℕ) [Fact q.Prime] :=
  univ.filter fun u:ZMod q => q^2 ≤ 4*(solo p f u).card^2 * debt p f u

noncomputable def danger (p:ℕ) [Fact p.Prime] (f:I→Point) (q:ℕ) [Fact q.Prime] :=
  risky p f q ∪ (univ.filter fun u:ZMod q => (pile f u).card<2)

theorem Board.danger_le (h:Board q p f) (b:Test q p) (gap:2*q<p) :
    (danger p f q).card ≤ 3*(risky p f q).card := by
  let R := risky p f q
  let W := univ.filter fun u:Q => (pile f u).card<2
  have point (u:Q) (_:u∈univ) : (pile f u).card + (if u∈W then 1 else 0) ≤
      2 + 2*(if u∈R then 1 else 0) := by
    by_cases sm : (pile f u).card<2
    · split <;> omega
    rw [ite_eq_right (show u∉W from fun e => sm (mem_filter.mp e).2)]
    by_cases up : 2<(pile f u).card
    · have r : u∈R := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have le := h.excess b u
        have lo := Nat.le_mul_of_pos_right (4*q^2) (Nat.pow_pos
          (show 0<(pile f u).card-2 by omega) (n:=3))
        rw [mul_assoc 4]
        omega
      rw [ite_eq_left r]
      exact h.light b u
    omega
  have cnt := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,smul_eq_mul] at cnt
  have tot : ∑ u:Q,(pile f u).card=p+1 := by
    unfold pile
    rw [sum_card_fiberwise_eq_card_filter _ univ (fun i => low q (f i)),
      filter_true_of_mem (fun i _ => mem_univ _),(h.spectrum 0 0).1]
  rw [tot] at cnt
  simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at cnt
  exact (card_union_le R W).trans (show R.card+W.card≤3*R.card by omega)

theorem Board.risky_cube (h:Board q p f) (b:Test q p) :
    (risky p f q).card^3 ≤ 32*(38*p+6)^2 := by
  let R := risky p f q
  let w (u:Q) : ℕ := if u∈R then 1 else 0
  have local_step (u:Q) : q^2*(w u)^3 ≤ (solo p f u).card^2 * (4*debt p f u) := by
    unfold w
    split
    next hu =>
      rw [one_pow,mul_one,mul_left_comm,←mul_assoc]
      exact (mem_filter.mp hu).2
    simp
  have cmp := cubic_total w (fun u:Q => (solo p f u).card) (fun u => 4*debt p f u)
    (q^2) local_step
  rw [←mul_sum,total_debt] at cmp
  have g : ∑ u,w u = R.card := by simp [w]
  rw [g] at cmp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Tree.prime q).pos (n:=2))
  apply cmp.trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (h.line_total b) 2)
    (Nat.mul_le_mul_left 4 (h.energy b))).trans
  exact le_of_eq (by ring)

#print axioms Board.danger_le
#print axioms Board.risky_cube
end Torus.Bridge
