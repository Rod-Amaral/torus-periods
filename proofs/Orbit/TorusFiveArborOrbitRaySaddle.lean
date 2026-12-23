import TorusFiveArborOrbitRaySelection
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


def saddle (q p a b:ℕ):=2^a*q^(b+1)*p
def ceiling (q p a b:ℕ):=p^2*(2^(a+1)*q^(b+2))

structure EdgeData (q p a b:ℕ):Prop where
  prime:p.Prime
  qprime:q.Prime
  big:17≤q
  large:12*q+4≤p
  low:0<b
  hi:q^b<p+1
  W:separation q p (missed q p b)
  Z:failAt q p a b
  high:2*(p+1)≤q^(b+1)
  room:q*(p+1)≤2^(a+1)

theorem EdgeData.positive (E:EdgeData q p a b):0<saddle q p a b:=by
  have :=E.prime.pos
  have :=E.qprime.pos
  unfold saddle
  positivity

theorem EdgeData.base (E:EdgeData q p a b):p+1≤2^a:=by
  have V:=Nat.mul_le_mul_right (p+1) (show 2≤q by have :=E.big;omega)
  have :=E.room
  rw [pow_succ'] at this
  omega

theorem EdgeData.size (E:EdgeData q p a b):1<2*q*p:=by
  have :=E.big
  exact one_lt_mul_of_lt_of_le (by omega) E.prime.one_lt.le

theorem EdgeData.upper (E:EdgeData q p a b):SetPeriod (2*q*p) (ceiling q p a b):=by
  have :=E.big
  have :=E.prime.pos
  apply (period_iff_formula_dvd E.size).mpr
  exact ⟨by unfold ceiling;positivity,
    (power_bracket E.prime E.qprime (by omega) E.large E.hi E.high E.room).2⟩

theorem EdgeData.below (E:EdgeData q p a b):
    tau (2*q*p) (saddle q p a b)<2*q*q^b:=by
  by_contra! V
  have P:=E.prime
  have Q:=E.qprime
  have W:=E.W
  have :=E.large
  have :=E.big
  have T:2*q*(p+1)≤tau (2*q*p) (saddle q p a b)+missed q p b:=by
    have :=Nat.mul_le_mul_left (2*q) E.hi.le
    rw [missed,Nat.mul_sub]
    omega
  have X:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have Y:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr (by omega)
  have U:=((X.mul_left Y).mul_left ((X.pow_left a).mul_left (Y.pow_left (b+1))))
  let _ : Fact q.Prime:=⟨Q⟩
  have L:=primary_labels P (Nat.mul_pos (Nat.pow_pos Nat.prime_two.pos) (Nat.pow_pos Q.pos))
    (separated_pair Q E.big W) (U.mul_right U) T
  exact E.Z.not_ge (labels E.big (by have :=W.1;omega) L)


end Torus.Duplex.Ridge.Palette
