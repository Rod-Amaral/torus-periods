import TorusFivePeakBuds
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d k t:ℕ} {i j l A B:ZMod p} {f:ℕ→ZMod p}

theorem other_fraction (ho:2<p) (a:ℕ) (j:F) :
    p^(a+1)<2*((range (p^(a+1))).filter fun x:ℕ => (x:F)≠j).card := by
  rw [card_filter,sum_digits]
  simp only [put_cast,sum_const,card_range,smul_eq_mul,←mul_sum,sum_boole,Nat.cast_id]
  have e : (univ.filter (fun t:F => t≠j)).card=p-1 := by
    rw [show (univ.filter (fun t:F => t≠j))=univ.erase j by
      ext t;simp,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [e,pow_succ',mul_left_comm 2,mul_comm (p^a)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (prime p).pos)

theorem Tint.wall (ho:2<p) (ha:0<a) (v:Tint p (a+2) d z f) (h:Feasible p (a+2) n z)
    (li:l≠i) (ne:A≠B)
    (one:∀ y<p^(a+1), f (put l y)=A)
    (others:∀ u:F, u≠j → ∀ x<p^a, f (put i (put u x))=B) :
    heightIndex p (a+1)+d+2≤n := by
  let S := (range (p^(a+1))).filter fun x:ℕ => (x:F)≠j
  have g : Cohort (a+1) d z l i (B.val-A.val) S := by
    intro x hx y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    obtain ⟨u,t,ht,rfl⟩ := breakdown (mem_range.mp hy)
    rw [put_cast] at e
    simpa only [one x hx,others u e t ht] using v _ (put_lt l hx) _ (put_lt i (put_lt u ht))
  apply g.price ha (filter_subset _ _) (other_fraction ho a j) h li.symm
  simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact sub_ne_zero.mpr ne.symm

#print axioms Tint.wall
end Torus.Pencil
