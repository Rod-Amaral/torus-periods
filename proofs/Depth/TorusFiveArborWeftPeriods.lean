import TorusFiveArborWeftSlope
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem line_equal (R:r≠0)
    (M:matchAt 3 d j r ((y:ℤ)-x) (z y-z x))
    (K:matchAt 3 d j r ((v:ℤ)-x) (z v-z x))
    (Q:(3:ℤ)^(d+j+1)∣z v-z y):
    (3:ℤ)^(j+1)∣(v:ℤ)-y:=by
  unfold matchAt at M K
  have H:=K.sub M
  rw [←mul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,show j+1+d=d+j+1 by omega] at H
  have P:=dvd_add (Int.modEq_iff_dvd.mp H) Q
  rw [sub_add_cancel,mul_assoc,add_assoc d j 1,pow_add] at P
  have T:=(mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(3:ℤ)≠0))).mp P
  apply precision (val_prime R)
  rw [zero_add,mul_comm]
  exact T

theorem combined (K:(2:ℤ)^(g+1)∣(v:ℤ)-y) (P:(3:ℤ)^(j+1)∣(v:ℤ)-y):
    y≡v [MOD 3^(j+1)*2^(g+1)]:=by
  have E:Nat.Coprime (3^(j+1)) (2^(g+1)):=
    ((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  rw [←Nat.modEq_and_modEq_iff_modEq_mul E]
  constructor
  · rw [←Int.natCast_modEq_iff,Int.modEq_iff_dvd,Nat.cast_pow]
    exact P
  rw [←Int.natCast_modEq_iff,Int.modEq_iff_dvd,Nat.cast_pow]
  exact K

theorem bit_bound (X:x<3^(a+1)) (Y:y<3^(a+1)) (N:x≠y)
    (E:Exact 3 j ((y:ℤ)-x)) (V:Exact 2 g ((y:ℤ)-x)):
    3^j*2^g<3^(a+1):=by
  by_contra! R
  apply different (m:=1) (p:=3^j*2^g)
    (by simpa using X.trans_le R) (by simpa using Y.trans_le R) N
  have K:Nat.Coprime (3^j) (2^g):=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  rw [pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff,←Nat.modEq_and_modEq_iff_modEq_mul K]
  constructor
  · rw [←Int.natCast_modEq_iff,Int.modEq_iff_dvd,Nat.cast_pow];exact E.1
  rw [←Int.natCast_modEq_iff,Int.modEq_iff_dvd,Nat.cast_pow];exact V.1
end Torus.Pencil.Stagger
