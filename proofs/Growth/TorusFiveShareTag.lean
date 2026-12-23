import TorusFiveBlockCases
import TorusFiveBoxPower
namespace Torus.Block.Share
open Digits Interleave Refine Pencil
variable {a b d m n k p q t j r l x y h:ℕ} {z:ℕ → ℤ}


def sign (q x:ℕ) := if 2*(x%q)<q then 0 else 1

def part (q l x i:ℕ) := i/q + (q^l/2)*sign q x

def tag (q l x i:ℕ) := part q l x i + q^l*(i%q)

theorem part_half (hi:x < q*(q^l/2)) : x/q < q^l/2 := by
  rw [mul_comm] at hi
  apply (Nat.div_lt_iff_lt_mul (by by_contra! h;rw [show q=0 by omega,mul_zero] at hi;omega:0<q)).2
  exact hi

theorem part_lt (hi:t < q*(q^l/2)) : part q l x t < q^l := by
  have:=part_half hi
  unfold part sign
  split <;> simp only [mul_zero,mul_one] <;> omega

theorem tag_lt (hq:0<q) (hi:t < q*(q^l/2)) : tag q l x t < q^(l+1):=by
  have b := part_lt (x:=x) hi
  have c := Nat.mul_le_mul_left (q^l) (show t%q+1≤q from Nat.mod_lt _ hq)
  rw [mul_add,mul_one] at c
  rw [tag,pow_succ]
  omega

theorem part_eq (hi:t < q*(q^l/2)) (hj:r < q*(q^l/2))
    (e:tag q l x t≡tag q l y r [MOD q^l]) : part q l x t=part q l y r:=by
  unfold tag Nat.ModEq at e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (part_lt hi),Nat.mod_eq_of_lt (part_lt hj)] at e
  exact e

theorem split_tag (hi:t < q*(q^l/2)) (hj:r < q*(q^l/2))
    (e:tag q l x t≡tag q l y r [MOD q^l]) : sign q x=sign q y ∧ t/q=r/q:=by
  have E:=part_eq hi hj e
  have A:=part_half hi
  have B:=part_half hj
  have T:=Nat.zero_le (t/q)
  have R:=Nat.zero_le (r/q)
  unfold part sign at E
  unfold sign
  split_ifs at * <;> simp only [mul_zero,mul_one] at E <;> omega

theorem tag_inj (hq:0<q) (hi:t < q*(q^l/2)) (hj:r < q*(q^l/2))
    (e:tag q l x t=tag q l y r) : t=r:=by
  have s: tag q l x t≡tag q l y r [MOD q^l]:=by rw [e]
  have F:=(split_tag hi hj s).2
  have D:=part_eq hi hj s
  rw [tag,tag,D,add_right_inj] at e
  have A:=Nat.mod_add_div t q
  rw [F,mul_left_cancel₀ (by positivity:q^l≠0) e] at A
  exact A.symm.trans (Nat.mod_add_div r q)

#print axioms split_tag
#print axioms tag_inj
end Torus.Block.Share
