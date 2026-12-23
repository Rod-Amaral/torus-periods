import TorusFiveFallAccount
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
open Torus.RowGraph

def exception (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) : ℕ :=
  if (p-2)*p^a<useU p (a+1) z x then 1 else 0

theorem Feasible.active_count (h : Feasible p (a+1) n z) (odd:2<p)
    (act : Active (root p z)) :
    ∑ x∈range (p^(a+1)), exception p a z x ≤ p^a := by
  let f := root p z
  have one (i:F) (x:ℕ) (hx:x<p^a) :
      exception p a z (put i x) ≤ if rowSize f i=1 then 1 else 0 := by
    unfold exception
    rw [use_step h.lip,(no_second h.lip h.free act i).load_eq hx,mul_zero,add_zero]
    split
    next hi =>
      have big := Nat.lt_of_mul_lt_mul_right hi
      have cnt : rowSize f i+(outside f i).card=p := by
        unfold rowSize Square.part outside
        simpa [ZMod.card] using
          (card_filter_add_card_filter_not (s:=univ) (fun j => f j=f i))
      have pos : 0<rowSize f i := card_pos.mpr ⟨i,Square.mem_part.mpr rfl⟩
      change p-2 < (outside f i).card at big
      rw [ite_eq_left (show rowSize f i=1 by omega)]
    exact Nat.zero_le _
  have small : (univ.filter fun i => rowSize f i=1).card ≤ 1 :=
    card_le_one.mpr (fun _ hi _ hj =>
      h.oblique.singleton odd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [sum_digits]
  apply le_trans (sum_le_sum (g:=fun i => ∑ _x∈range (p^a),
    if rowSize f i=1 then 1 else 0) fun i _ =>
      sum_le_sum fun x hx => one i x (mem_range.mp hx))
  simp only [sum_const,card_range,smul_eq_mul,←mul_sum,sum_boole,Nat.cast_id]
  exact (Nat.mul_le_mul_left _ small).trans (by simp)

#print axioms Feasible.active_count
end Torus.Pencil
