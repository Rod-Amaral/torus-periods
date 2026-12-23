import TorusFiveArborOrbitRaySeamData
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem SeamData.need (F:SeamData q p a b):
    Compels q p (q*(p+1)-2^(a+1)) (q^(b+1)):=by
  have P:=F.prime
  have Q:=F.qprime
  have :=F.big
  have L:=F.gap
  apply High.needs Q P Q.pos Nat.one_pos (by rw [pow_one])
  · rw [pow_one,Nat.div_self Q.pos,Nat.div_one]
    exact F.size
  rw [pow_one,formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q,
    Nat.div_self Q.pos,Nat.div_one]
  by_contra! h
  have :=(Nat.clog_le_iff_le_pow Q.one_lt).mp (show
    Nat.clog q (p+1-(q*(p+1)-2^(a+1)))≤b-1 by omega)
  omega

theorem SeamData.full (F:SeamData q p a b):
    tau (q*p) (q^(b+1)*p)=q*(p+1):=by
  have Q:=F.qprime
  have :=F.big
  have L:=F.gap
  have H:=Linear.sharp Q Nat.one_pos F.prime (Or.inr F.large) (b+1)
  rw [pow_one,formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q,L.2.2] at H
  exact H.mpr (by omega)

theorem SeamData.single (F:SeamData q p a b):
    (exactFormula (2*q*p)).factorization 2≤a+1 ↔
      tau (2*q*p) (2^(a+1)*q^(b+1)*p)=2*q*(p+1):=by
  have P:=F.prime
  have Q:=F.qprime
  have :=F.big
  have :=F.large
  have X:=F.base
  have C:=(Nat.coprime_primes Q Nat.prime_two).mpr (by omega)
  have D:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
  have E:=(Nat.coprime_primes Q P).mpr (by omega)
  have Y:target 2 1 a=a+1:=by
    rw [target, formula_binary _ Nat.one_pos,Nat.factorization_pow_self Nat.prime_two]
    omega
  have W:=High.one_height Nat.prime_two Nat.one_pos P Q.pos (C.mul_left D) E
    (by rw [pow_one];omega) (k:=a) (by rw [pow_succ];omega) (by omega)
    (Nat.pow_pos Q.pos) (C.pow_left (b+1)) F.need F.full
  rw [pow_one,mul_comm q 2,Y,mul_comm _ (2^(a+1)),←mul_assoc,←mul_assoc] at W
  exact W

theorem SeamData.test (F:SeamData q p a b):
    (exactFormula (2*q*p)).factorization 2≤a+1 ↔
      Labels (2*q) (2^(a+1)*q^(b+1)) (p+1):=by
  have :=F.big
  exact F.single.trans (hit_iff F.prime F.qprime (by omega) F.large)

end Torus.Duplex.Ridge.Palette
