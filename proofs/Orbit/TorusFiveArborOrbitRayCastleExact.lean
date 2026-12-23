import TorusFiveArborOrbitRayCastleThreshold
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


def Rounded (r q a p:ℕ):Prop :=
  Fits r p (r*(p+1)-q^Nat.clog q (p+1)-1)
    (demand r (p+1) (q^Nat.clog q (p+1)) (q^a))

theorem exact_from_fits (Q:q.Prime) (A:0<a) (P:p.Prime) (R:2≤r)
    (C:r.Coprime q) (large:2*(r*q^a)<p) (range:Linear.Range q p)
    (F:Rounded r q a p):
    (exactFormula (r*q^a*p)).factorization q=
      (exactFormula (q^a)).factorization q+(Nat.clog q (p+1)-1):=by
  have B:r<p:=(Nat.le_mul_of_pos_right r (Nat.pow_pos Q.pos (n:=a))).trans_lt (by omega)
  have D:=C.mul_left ((Nat.coprime_primes P Q).mpr (Linear.smaller Q range).ne')
  have L:=Nat.clog_pos Q.one_lt (show 1<p+1 by have :=P.pos;omega)
  apply le_antisymm _
    (Extension.lower Q A P (by omega) D (Nat.coprime_of_lt_prime (by omega) B P).symm range large)
  apply upper_from_fits Q A P R D large
  · rw [Nat.sub_add_cancel L];exact Nat.le_pow_clog Q.one_lt _
  rw [Nat.sub_add_cancel L]
  exact F

theorem single_rounding (Q:q.Prime) (O:2<q) (P:p.Prime) (R:2≤r)
    (C:r.Coprime q) (large:2*(r*q)<p) (range:Linear.Range q p)
    (F:Rounded r q 1 p):
    (exactFormula (r*q*p)).factorization q=Nat.clog q (p+1)+1:=by
  have X:=exact_from_fits Q Nat.one_pos P R C (by rwa [pow_one]) range F
  rw [pow_one,formula_odd_prime _ Q O,Nat.factorization_pow_self Q] at X
  have :=Nat.clog_pos Q.one_lt (show 1<p+1 by have :=P.pos;omega)
  omega
end Torus.High
