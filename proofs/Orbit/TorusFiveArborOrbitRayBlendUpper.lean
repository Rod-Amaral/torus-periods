import TorusFiveArborOrbitRayBlend
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


structure BlendData (q p a b:ℕ):Prop where
  prime:p.Prime
  qprime:q.Prime
  big:17≤q
  large:12*q+4≤p
  level:Nat.clog q (p+1)=b
  base:p+1≤2^a
  slack:∃d:ℕ,129*(d+8*q)+257≤p ∧ q^(b-1)+d<p+1 ∧ q*(p+1)≤2^(a+1)+d+1
  budget:p+1+(q-1)*(2*(p+1)-q^b)≤2^(a+1)
  short:Relay.check q p a b

theorem BlendData.binary (E:BlendData q p a b):
    (exactFormula (2*q*p)).factorization 2≤a+1:=by
  obtain ⟨_,W,G,F⟩:=E.slack
  exact blend_binary E.prime E.qprime E.big E.large E.level W G F E.budget

theorem BlendData.size (E:BlendData q p a b):1<2*q*p:=by
  have :=E.big
  exact one_lt_mul_of_lt_of_le (by omega) E.prime.one_lt.le

theorem BlendData.height (E:BlendData q p a b):p+1≤q^b:=by
  rw [←E.level];exact Nat.le_pow_clog E.qprime.one_lt _

theorem BlendData.upper (E:BlendData q p a b):SetPeriod (2*q*p) (ceiling q p a b):=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.large
  have :=E.big
  have Y:0<ceiling q p a b:=by have :=P.pos;unfold ceiling;positivity
  have V:=(formula_period _ E.size).1.1.1
  apply Cutoff.from_parts E.size Y
  intro r H
  by_cases D:r=2
  · subst r
    have X:2^(a+1)∣ceiling q p a b:=dvd_mul_of_dvd_right (dvd_mul_right ..) _
    exact E.binary.trans ((Nat.prime_two.pow_dvd_iff_le_factorization Y.ne').mp X)
  have L:q*(p+1)≤2^(a+1+1):=by
    obtain ⟨d,W,_,F⟩:=E.slack
    have :=E.base
    rw [pow_succ 2 (a+1),pow_succ 2 a]
    rw [pow_succ 2 a] at F
    omega
  have B:=Ridge.ceiling P Q (by omega) E.large L E.height
  have X:exactFormula (2*q*p)∣ceiling q p a b*2^1:=by
    unfold ceiling
    rwa [show p^2*(2^(a+1)*q^(b+2))*2^1=p^2*(2^(a+1+1)*q^(b+2)) by ring]
  have F:=((Nat.factorization_le_iff_dvd V.ne' (Nat.mul_pos Y (Nat.pow_pos Nat.prime_two.pos)).ne').mpr X) r
  rwa [ArcHeight.val_away Nat.prime_two (Nat.mem_primeFactors.mp H).1 D Y] at F


end Torus.Duplex.Ridge.Palette
