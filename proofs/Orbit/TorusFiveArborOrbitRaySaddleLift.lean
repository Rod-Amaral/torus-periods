import TorusFiveArborOrbitRaySaddle
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem EdgeData.left (E:EdgeData q p a b):
    tau (2*q*p) (saddle q p a b*2)=2*tau (q*p) (q^(b+1)*p):=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.big
  have :=E.large
  have V:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have W:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  have D:¬2∣p^2*q^(b+2):=Nat.prime_two.coprime_iff_not_dvd.mp
    ((V.pow_right _).mul_right (W.pow_right _))
  have C:(ceiling q p a b).factorization 2≤a+1:=by
    rw [ceiling,mul_left_comm _ (2^(a+1)),Nat.factorization_mul (by positivity)
      (by have :=P.pos;positivity),add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd D,add_zero]
  rw [saddle,show 2^a*q^(b+1)*p*2=2^(a+1)*q^(b+1)*p by ring]
  exact small_binary P Q (by omega) (by omega) ((setPeriod_iff E.size).mp E.upper) C b

theorem EdgeData.right (E:EdgeData q p a b):
    tau (2*q*p) (saddle q p a b*q)=2*q*(p+1):=by
  rw [saddle,show 2^a*q^(b+1)*p*q=2^a*q^(b+1+1)*p by ring]
  exact high_q E.prime E.qprime (by have :=E.big;omega) E.large E.base E.high

theorem EdgeData.top (E:EdgeData q p a b):
    tau (2*q*p) (saddle q p a b*p)=4*q*p:=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.big
  have :=E.large
  have V:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have W:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr (by omega)
  have G:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  have C:=(V.mul_left W).mul_left ((V.pow_left a).mul_left (W.pow_left (b+1)))
  have B:tau 2 (2^a)=4:=by
    have H:=power_full_iff (b:=a) Nat.prime_two (by decide:0<1)
    rw [formula_binary 1 (by decide),Nat.factorization_pow_self Nat.prime_two] at H
    exact H.mpr (by by_contra! L;have :=E.base;rw [show a=0 by omega,pow_zero] at this;omega)
  rw [saddle,mul_assoc _ p p,←sq,
    big_prime P (by omega) (by positivity) C (by omega) le_rfl,
    big_prime Q (by decide) (by positivity) (G.mul_left (G.pow_left _)) (by omega)
      (by have :=E.low;omega),B]
  ring


end Torus.Duplex.Ridge.Palette
