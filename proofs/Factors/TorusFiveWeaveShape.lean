import TorusFiveWeaveExtend
namespace Torus.Pencil.Pad
open Torus.Digits Torus.Tree
variable {p a b k x y z : ℕ} [Fact p.Prime]
variable (C : Head p) (w : ℕ→ℤ)

theorem key (i j:ZMod p) (x:ℕ) : (digit p (put i (put j x))).val=i.val+p*j.val := by
  have lt : i.val+p*j.val<p^2 := by
    have := put_lt i (show j.val < p^1 by simpa using j.val_lt)
    exact this
  change (i.val+p*(j.val+p*x))%(p^2)=_
  rw [mul_add,←add_assoc,←mul_assoc p p x,←sq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem same_prefix (i j:ZMod p) (x:ℕ) :
    pack C w (put i (put j x)) ≡ pack C w (put i (put j 0)) [ZMOD (p:ℤ)^4] := by
  have eq : digit p (put i (put j x))=digit p (put i (put j 0)) := Fin.ext (by rw [key,key])
  exact (first_y C w _).trans (by rw [eq]; exact (first_y C w _).symm)

theorem different (i j l:ZMod p) (lj:l≠j) :
    ¬pack C w (put i (put l 0)) ≡ pack C w (put i (put j 0)) [ZMOD (p:ℤ)^4] := by
  intro e
  let X := digit p (put i (put j 0))
  let Y := digit p (put i (put l 0))
  have ne : X≠Y := by
    intro he
    have f := congrArg Fin.val he
    unfold X Y at f
    rw [key,key] at f
    exact lj ((ZMod.val_injective p) (Nat.eq_of_mul_eq_mul_left (prime p).pos
      (Nat.add_left_cancel f.symm)))
  have co : C.code X ≡ C.code Y [ZMOD (p:ℤ)^4] :=
    (first_y C w _).symm.trans (e.symm.trans (first_y C w _))
  apply (C.pairs X Y ne).2
  apply dvd_trans _ (Int.modEq_iff_dvd.mp co)
  unfold Cube.factor
  split
  · rw [←pow_succ]
  rw [mul_one]
  exact pow_dvd_pow _ (by decide)

theorem shape (lip : Lip p w) (a:ℕ) (i:ZMod p) :
    DistinctRows p a (child (pack C w) i) := by
  constructor
  · intro j x _
    have c := same_prefix C w i j x
    rw [Int.modEq_iff_dvd,dy (packed C w lip),pow_succ'] at c
    rw [Int.modEq_iff_dvd]
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp c
  intro j l lj e
  apply different C w i j l lj
  rw [Int.modEq_iff_dvd,dy (packed C w lip),pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp e)

#print axioms shape
end Torus.Pencil.Pad
