import TorusFiveArborOrbitRayBlendUpper
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem BlendData.positive (E:BlendData q p a b):0<saddle q p a b:=by
  have :=E.prime.pos
  have :=E.qprime.pos
  unfold saddle
  positivity

theorem BlendData.left (E:BlendData q p a b):
    tau (2*q*p) (saddle q p a b*2)=2*q*(p+1):=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.big
  have :=E.large
  have H:=Linear.sharp Q Nat.one_pos P (Or.inr E.large) (b+1)
  rw [pow_one,formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q,E.level] at H
  have V:1≤b:=by rw [←E.level];exact Nat.clog_pos Q.one_lt (by omega)
  rw [saddle,show 2^a*q^(b+1)*p*2=2^(a+1)*q^(b+1)*p by ring,
    small_binary P Q (by omega) (by omega) (formula_period _ E.size).1.1 E.binary,H.mpr (by omega),
    mul_assoc]

theorem BlendData.right (E:BlendData q p a b):
    tau (2*q*p) (saddle q p a b*q)=2*q*(p+1):=by
  have :=E.big
  rw [saddle,show 2^a*q^(b+1)*p*q=2^a*q^(b+1+1)*p by ring]
  apply high_q E.prime E.qprime (by omega) E.large E.base
  rw [pow_succ']
  exact Nat.mul_le_mul (by omega) E.height

theorem BlendData.top (E:BlendData q p a b):
    tau (2*q*p) (saddle q p a b*p)=2*(2*q*p):=by
  have :=E.big
  have :=E.large
  apply (Cutoff.max_three E.qprime (by omega) E.prime (by omega)
    (Nat.mul_pos E.positive E.prime.pos)).mpr
  rw [saddle,mul_assoc _ p p,←sq]
  have A:1≤a:=by by_contra! L;have :=E.base;rw [show a=0 by omega,pow_zero] at this;omega
  have B:1≤b:=by rw [←E.level];exact Nat.clog_pos E.qprime.one_lt (by omega)
  exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul (dvd_pow_self _ (by omega:a≠0))
    (pow_dvd_pow _ (by omega))) _

theorem BlendData.below (E:BlendData q p a b):
    tau (2*q*p) (saddle q p a b)<2*q*(p+1):=by
  have U:=mono_height E.size E.positive (dvd_mul_right _ 2)
  rw [E.left] at U
  exact lt_of_le_of_ne U (Palette.low E.prime E.qprime E.big E.large E.short)


end Torus.Duplex.Ridge.Palette
