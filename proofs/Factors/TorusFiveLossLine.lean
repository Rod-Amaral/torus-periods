import TorusFiveLossRows
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


def lineMass (f:ZMod p→ZMod p→ZMod p) (r c:ZMod p) :=
  ∑ l:ZMod p, ∑ k:ZMod p, if f l k-r*l=c then 1 else (0:ℕ)

theorem second_match (hz:Lip p z) (flat:¬Active (root p z)) (r i j l t:F) :
    matchAt p 1 0 r ((put l t.val:ℤ)-put i j.val) (z (put l t.val)-z (put i j.val)) ↔
      root p (child z l) t-r*l=root p (child z i) j-r*i := by
  have hn := Int.natCast_ne_zero.mpr (prime p).ne_zero
  have same : root p z l=root p z i := Classical.byContradiction fun ne => flat ⟨l,i,ne⟩
  have eq {A B:ℤ} : p*A ≡ p*B [ZMOD (p:ℤ)*p] ↔ A ≡ B [ZMOD p] :=
    ⟨Int.ModEq.mul_left_cancel' hn,fun h => h.mul_left'⟩
  rw [matchAt,pow_one,digit_div hz l,digit_div hz i,same,add_sub_add_left_eq_sub,
    ← mul_sub,mul_assoc,sq,eq,← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val,root]
  constructor <;> intro he <;> linear_combination he

theorem cross_total (hz:Lip p z) (flat:¬Active (root p z)) (r i j:F) :
    cross 1 1 r z i j.val+multRow (root p (child z i)) j=
      lineMass (fun l => root p (child z l)) r (root p (child z i) j-r*i) := by
  rw [cross,lineMass,← sum_erase_add _ _ (mem_univ i)]
  conv_rhs => rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,add_zero,
    sub_left_inj,multRow,card_filter]
  congr 1
  apply sum_congr rfl
  intro l hl
  have ne := (mem_erase.mp hl).1
  rw [sum_digits p 0]
  simp only [pow_zero,sum_range_one,put_zero,second_match hz flat,ne,
    not_false_eq_true,true_and]

variable {j l t:ZMod p}

theorem Feasible.line_load (h:Feasible p 2 n z) (flat:¬Active (root p z))
    (nr:r≠0) (li:l≠i)
    (eq:root p (child z l) t-r*l=root p (child z i) j-r*i) :
    load 2 1 r z (put i j.val)+multRow (root p (child z i)) j=
      lineMass (fun s => root p (child z s)) r (root p (child z i) j-r*i) := by
  have hj : j.val<p^1 := by rw [pow_one];exact ZMod.val_lt j
  have ht : t.val<p^1 := by rw [pow_one];exact ZMod.val_lt t
  have v := load_any (d:=1) h.free (put_lt i hj) nr
  have ne : cross 1 1 r z i j.val≠0 :=
    fun e => no_match li ht e ((second_match h.lip flat _ _ _ _ _).mpr eq)
  rw [load_step h.lip,pow_one] at v
  have small : load 1 1 r (child z i) j.val=0 := by
    by_contra u
    have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero u)
    omega
  rw [load_step h.lip,small,mul_zero,add_zero,cross_total h.lip flat]

#print axioms Feasible.line_load
end Torus.Pencil
