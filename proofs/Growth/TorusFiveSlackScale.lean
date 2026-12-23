import TorusFiveSlackAll
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}

theorem second_any (hz:Lip p z) (flat:¬Active (root p z)) (r i j l t:F) (x y:ℕ) :
    matchAt p 1 0 r ((put l (put t y):ℤ)-put i (put j x)) (z (put l (put t y))-z (put i (put j x))) ↔
      root p (child z l) t-r*l=root p (child z i) j-r*i := by
  have hn := Int.natCast_ne_zero.mpr (prime p).ne_zero
  have same : root p z l=root p z i := Classical.byContradiction fun ne => flat ⟨l,i,ne⟩
  have eq {A B:ℤ} : p*A ≡ p*B [ZMOD (p:ℤ)*p] ↔ A ≡ B [ZMOD p] :=
    ⟨Int.ModEq.mul_left_cancel' hn,fun h => h.mul_left'⟩
  rw [matchAt,pow_one,digit_div hz l,digit_div hz i,same,add_sub_add_left_eq_sub,
    ← mul_sub,mul_assoc,sq,eq,← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val,residue (Lip.sub hz l),residue (Lip.sub hz i)]
  constructor <;> intro he <;> linear_combination he


theorem scale_cross (hz:Lip p z) (flat:¬Active (root p z)) (r i j:F) (x a:ℕ) :
    cross (a+1) 1 r z i (put j x)=cross 1 1 r z i j.val*p^a := by
  rw [cross,cross,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [sum_digits p a,sum_digits p 0,sum_mul]
  apply sum_congr rfl
  intro t _
  simp only [pow_zero,sum_range_one,put_zero]
  have C (y:ℕ) :
      matchAt p 1 0 r ((put l (put t y):ℤ)-put i (put j x))
        (z (put l (put t y))-z (put i (put j x))) ↔
      matchAt p 1 0 r ((put l t.val:ℤ)-put i j.val) (z (put l t.val)-z (put i j.val)) :=
    (second_any hz flat r i j l t x y).trans (second_match hz flat r i j l t).symm
  simp only [C,sum_const,card_range,smul_eq_mul,mul_comm]

#print axioms scale_cross

end Torus.Pencil
