import TorusFiveArborOrbitRaySeamSingle
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


theorem SeamData.divides (F:SeamData q p a b):ceiling q p a b∣exactFormula (2*q*p):=by
  have hp:=F.prime
  have hq:=F.qprime
  have big:=F.big
  have large:=F.large
  have short:=F.short
  have sb:=F.top
  have ub:=F.base
  have odd : 2<q := by omega
  have qa : 2*(p+1)≤q*(p+1) := Nat.mul_le_mul_right _ odd.le
  have uq : 2*(p+1)≤q^(b+1) := by rw [pow_succ'];exact qa.trans (Nat.mul_le_mul_left q sb)
  have L := low hp hq big large short
  have J := high_q hp hq odd large ub uq
  have hm:=F.width
  have hper := (formula_period _ hm).1.1
  have ppos := hp.pos
  have qpos := hq.pos
  have W : 2^(a+1)∣exactFormula (2*q*p) := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hper.1.ne').mpr
    by_contra! h
    apply L
    rw [small_binary hp hq odd (by omega) hper (by omega: (exactFormula (2*q*p)).factorization 2≤a),
      F.full,mul_assoc]
  have R : q^(b+2)∣exactFormula (2*q*p) := by
    apply jump hm (n:=2^a*p) (by positivity) hq hper
    rw [mul_right_comm _ p (q^(b+1)),mul_right_comm _ p (q^(b+1+1)),J]
    exact L
  have P : p^2 ∣ exactFormula (2*q*p) := (dvd_mul_right _ _).trans
    (sandwich (m:=2*q) (by omega) hp (by omega) (family hq odd large)).1
  have c := Nat.coprime_of_lt_prime (n:=2*q) (by omega) (by omega) hp
  have d := (Nat.coprime_primes Nat.prime_two hq).mpr odd.ne
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ P (((d.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd W R)
  exact ((((c.of_dvd_right (dvd_mul_right 2 q)).pow_right _).mul_right
    ((c.of_dvd_right (dvd_mul_left q 2)).pow_right _))).pow_left _



theorem SeamData.bounds (F:SeamData q p a b):
    exactFormula (2*q*p)=ceiling q p a b ∨
    exactFormula (2*q*p)=2*ceiling q p a b:=by
  have :=F.big
  have H:=Ridge.ceiling F.prime F.qprime (by omega) F.large F.room F.top
  have C:exactFormula (2*q*p)∣2*ceiling q p a b:=by
    unfold ceiling
    rwa [show 2*(p^2*(2^(a+1)*q^(b+2)))=p^2*(2^(a+1+1)*q^(b+2)) by ring]
  obtain ⟨k,E⟩:=F.divides
  have P:0<ceiling q p a b:=by have :=F.prime.pos;unfold ceiling;positivity
  rw [E,mul_comm 2] at C
  have D: k∣2:=(Nat.dvd_of_mul_dvd_mul_left P C)
  rw [E]
  rcases (Nat.dvd_prime Nat.prime_two).mp D with rfl|rfl
  · left;ring
  right;ring

end Torus.Duplex.Ridge.Palette
