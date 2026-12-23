import TorusFiveArborSixthSlice
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

def mark (z:ℕ→ℤ) (p:ℤ) (d:ℕ) (r i:T) (x:ℕ):T:=
  ((((z (put i x)-p)/(3:ℤ)^d:ℤ):T)-r*i)

theorem fromMark (A:z (put i x)≡p [ZMOD (3:ℤ)^d]):
    z (put i x)-p=(3:ℤ)^d*((z (put i x)-p)/(3:ℤ)^d):=
  (Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp A.symm)).symm

theorem mark_iff (A:z (put i x)≡p [ZMOD (3:ℤ)^d]) (B:z (put l y)≡p [ZMOD (3:ℤ)^d]):
    mark z p d r i x=mark z p d r l y ↔
      matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
  have E:z (put l y)-z (put i x)=(3:ℤ)^d*
      ((z (put l y)-p)/(3:ℤ)^d-(z (put i x)-p)/(3:ℤ)^d):=by
    rw [mul_sub,←fromMark A,←fromMark B]
    ring
  rw [matchAt,E,mul_assoc,show 0+1+d=d+1 by omega,pow_succ,Nat.cast_ofNat]
  rw [show ∀v w:ℤ,(3:ℤ)^d*v≡(3:ℤ)^d*w [ZMOD (3:ℤ)^d*3] ↔ v≡w [ZMOD (3:ℤ)] from
    fun _ _=>⟨Int.ModEq.mul_left_cancel' (pow_ne_zero _ (by decide:(3:ℤ)≠0)),fun H=>H.mul_left'⟩,
    show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,mark]
  constructor <;> intro H <;> linear_combination -H

theorem mark_same (A:z (put i x)≡p [ZMOD (3:ℤ)^d]) (B:z (put i y)≡p [ZMOD (3:ℤ)^d]):
    mark z p d r i x=mark z p d r i y ↔
      z (put i x)≡z (put i y) [ZMOD (3:ℤ)^(d+1)]:=by
  have E:z (put i y)-z (put i x)=(3:ℤ)^d*
      ((z (put i y)-p)/(3:ℤ)^d-(z (put i x)-p)/(3:ℤ)^d):=by
    rw [mul_sub,←fromMark A,←fromMark B]
    ring
  rw [mark,mark,sub_left_inj,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,
    Int.modEq_iff_dvd,Nat.cast_ofNat,E,pow_succ,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(3:ℤ)≠0))]

#print axioms mark_iff
#print axioms mark_same

end Sixth

end Torus.Pencil.Trio.Reach
