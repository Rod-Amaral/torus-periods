import TorusFiveMeldLimit
namespace Torus.Duplex.Ridge.Meld
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Extension

theorem low (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:Short q p a b) : tau (2*q*p) (2^a*q^(b+1)*p) ≠ 2*q*(p+1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  exact Nat.not_le_of_lt short (labels big (by omega:3≤p+1)
    ((hit_iff hp hq (by omega) large).mp h))

theorem divides (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:Short q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    p^2*(2^(a+1)*q^(b+2))∣exactFormula (2*q*p) := by
  have odd : 2<q := by omega
  have qa : 2*(p+1)≤q*(p+1) := Nat.mul_le_mul_right _ odd.le
  have ub : p+1≤2^a := by rw [pow_succ] at sa;omega
  have uq : 2*(p+1)≤q^(b+1) := by rw [pow_succ'];exact qa.trans (Nat.mul_le_mul_left q sb)
  have L := low hp hq big large short
  have H := high_two hp hq odd large sa sb
  have J := high_q hp hq odd large ub uq
  have hm : 1<2*q*p := one_lt_mul_of_lt_of_le (by omega) hp.one_lt.le
  have hper := (formula_period _ hm).1.1
  have ppos := hp.pos
  have qpos := hq.pos
  have W : 2^(a+1)∣exactFormula (2*q*p) := by
    apply jump hm (n:=q^(b+1)*p) (by positivity) Nat.prime_two hper
    rw [mul_comm _ (2^a),←mul_assoc,mul_comm _ (2^(a+1)),←mul_assoc,H]
    exact L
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


end Torus.Duplex.Ridge.Meld
