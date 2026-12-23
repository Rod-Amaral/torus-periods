import TorusFiveArborOrbitRayWeighMany
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset Extension Near Tall Palette Torus.High
variable {a b d m n k p q t j r l:ℕ}
variable {x y h g z K M N:ℕ}


def targetBit (q p:ℕ):=q*(p+1)-(q+1)*(q^Nat.clog q (p+1)-(p+1))

theorem binary_at (Q:q.Prime) (O:17≤q) (P:p.Prime) (H:12*q+4≤p)
    (V:2^a<targetBit q p):
    a<(exactFormula (2*q*p)).factorization 2:=by
  by_contra! L
  let b:=Nat.clog q (p+1)
  have short:2^a+(q+1)*(q^b-(p+1))<q*(p+1):=Nat.lt_sub_iff_add_lt.mp V
  have E:=low P Q O H short
  have R:=Linear.sharp Q Nat.one_pos P (Or.inr H) (b+1)
  rw [pow_one,formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q] at R
  have U:tau (q*p) (q^(b+1)*p)=q*(p+1):=R.mpr (by unfold b;have :=Nat.clog_pos Q.one_lt (show 1<p+1 by omega);omega)
  have hm:1<2*q*p:=one_lt_mul_of_lt_of_le (by omega) P.one_lt.le
  apply E
  rw [small_binary P Q (by omega) (by omega) (formula_period _ hm).1.1 L b,U,mul_assoc]

theorem odd_at (Q:q.Prime) (O:17≤q) (P:p.Prime) (H:12*q+4≤p)
    (V:2^(Nat.clog 2 (p+1))<targetBit q p):
    Nat.clog q (p+1)+2≤(exactFormula (2*q*p)).factorization q:=by
  let a:=Nat.clog 2 (p+1)
  let b:=Nat.clog q (p+1)
  have Y:=Nat.le_pow_clog Q.one_lt (p+1)
  have short:2^a+(q+1)*(q^b-(p+1))<q*(p+1):=Nat.lt_sub_iff_add_lt.mp V
  have L:=low P Q O H short
  have J:=high_q P Q (by omega) H (Nat.le_pow_clog Nat.prime_two.one_lt (p+1))
      (show 2*(p+1)≤q^(b+1) by rw [pow_succ'];exact Nat.mul_le_mul Q.two_le Y)
  have hm:1<2*q*p:=one_lt_mul_of_lt_of_le (by omega) P.one_lt.le
  have hper:=(formula_period _ hm).1.1
  apply (Q.pow_dvd_iff_le_factorization hper.1.ne').mp
  have :=P.pos
  change q^(b+1+1)∣_
  apply jump hm (n:=2^a*p) (by positivity) Q hper
  rw [mul_right_comm _ p (q^(b+1)),mul_right_comm _ p (q^(b+1+1))]
  unfold a
  rw [J]
  exact L
end Torus.Duplex.Ridge.Weighted
