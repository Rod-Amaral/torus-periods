import TorusFiveArborOrbitRaySeamMany
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem Window.binary_length (W:Window q d (2^(a+1)) (q^b)) (F:SeamData q p a b):
    Nat.clog 2 (p+1)=a+1-Nat.log 2 q:=by
  let c:=Nat.log 2 q
  have P:=F.qprime
  have G:=F.big
  have R:=W.close.1
  have T:=F.top
  have U:=Nat.mul_le_mul_left q T
  have E:=F.below
  have L:2^c<q:=by
    apply lt_of_le_of_ne (Nat.pow_log_le_self _ P.ne_zero)
    intro C
    have X:q∣2^c:=by rw [C]
    have D:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
    exact P.coprime_iff_not_dvd.mp (D.pow_right _) X
  have Y:q<2^(c+1):=Nat.lt_pow_succ_log_self (by decide) _
  have J:c<a+1:=by
    have X:=Nat.mul_le_mul_right (q*q^b-2^(a+1)) (show q≤2048*q by omega)
    have V:=W.gap
    have S:=Nat.le_mul_of_pos_right q (show 0<q*q^b-2^(a+1) by omega)
    by_contra! h
    have :=Nat.pow_le_pow_right Nat.prime_two.pos h
    omega
  let n:=a+1-c
  have B:2^(a+1)=2^c*2^n:=by rw [←pow_add,Nat.add_sub_of_le J.le]
  change Nat.clog 2 (p+1)=n
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr
    apply Nat.le_of_mul_le_mul_left _ P.pos
    have C:=Nat.mul_le_mul_right (2^n) (show 2^c+1≤q from L)
    rw [add_mul,one_mul,←B] at C
    have D:q*q^b-2^(a+1)≤2^n:=by
      apply Nat.le_of_mul_le_mul_left _ (show 0<2^c by positivity)
      rw [←B]
      exact (Nat.mul_le_mul_right _ (show 2^c≤2048*q by omega)).trans R
    omega
  by_contra! h
  have H:=Nat.le_pow_clog Nat.prime_two.one_lt (p+1)
  have X:=Nat.mul_le_mul Y.le H
  rw [←pow_add] at X
  have A:c+1+Nat.clog 2 (p+1)≤a+1:=by unfold n at h;omega
  exact E.not_ge (X.trans (Nat.pow_le_pow_right Nat.prime_two.pos A))

theorem Window.ratio (W:Window q d (2^(a+1)) (q^b)) (F:SeamData q p a b)
    (G:SeamData q r a b):
    d*(r-p)≤2*(p+1):=by
  have A:=F.below
  have B:=Nat.mul_le_mul_left q G.top
  have C:=W.upper
  have X:q*(r-p)≤q*q^b-2^(a+1):=by
    rw [Nat.mul_sub]
    rw [mul_add,mul_one] at A B
    omega
  apply Nat.le_of_mul_le_mul_left _ F.qprime.pos
  rw [mul_left_comm q d,mul_left_comm q 2]
  exact ((Nat.mul_le_mul_left _ X).trans C).trans (Nat.mul_le_mul_left _ A.le)

end Torus.Duplex.Ridge.Palette
