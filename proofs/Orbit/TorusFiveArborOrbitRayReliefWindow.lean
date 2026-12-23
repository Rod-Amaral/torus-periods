import TorusFiveArborOrbitRayReliefChoices
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem price_near (O:17≤q) (Y:t≤q^b) (D:q^b≤2*t)
    (V:5*t≤q*(2*t-q^b)):t≤(q-1)*meetFloor q b t:=by
  let d:=2*t-q^b
  let j:=packLoss q b t
  have B:j*(q-2)≤2*(q^b-t):=Nat.div_mul_le_self _ _
  rw [mul_comm j,Nat.sub_mul] at B
  have L:2*j≤d:=by
    by_contra! h
    have X:=Nat.mul_le_mul_left q h.le
    rw [mul_left_comm q 2] at X
    have U:=Nat.mul_le_mul_right j O
    unfold d at *
    omega
  have E:meetFloor q b t=d-2*j:=by
    unfold meetFloor
    change 2*(t-j)-q^b=_
    unfold d at *
    omega
  rw [E,Nat.sub_mul,one_mul,Nat.mul_sub q d,mul_left_comm q 2]
  unfold d at *
  omega

theorem odd_window (Q:q.Prime) (O:17≤q) (P:p.Prime) (H:12*q+4≤p)
    (Y:p+1≤q^b) (D:q^b≤2*(p+1))
    (V:5*(p+1)≤q*(2*(p+1)-q^b)):
    b+2≤(exactFormula (2*q*p)).factorization q:=by
  let a:=Nat.clog 2 (p+1)
  have w:=price_near O Y D V
  have short:Relay.check q p a b:=by
    have :=rounded_two P.pos
    unfold Relay.check a
    omega
  have L:=low P Q O H short
  have J:=high_q P Q (by omega) H (Nat.le_pow_clog Nat.prime_two.one_lt (p+1))
      (show 2*(p+1)≤q^(b+1) by rw [pow_succ'];exact Nat.mul_le_mul Q.two_le Y)
  have hm:1<2*q*p:=one_lt_mul_of_lt_of_le (by omega) P.one_lt.le
  have hper:=(formula_period _ hm).1.1
  apply (Q.pow_dvd_iff_le_factorization hper.1.ne').mp
  have :=P.pos
  apply jump hm (n:=2^a*p) (by positivity) Q hper
  rw [mul_right_comm _ p (q^(b+1)),mul_right_comm _ p (q^(b+1+1))]
  unfold a
  rw [J]
  exact L

end Torus.Duplex.Ridge.Palette
