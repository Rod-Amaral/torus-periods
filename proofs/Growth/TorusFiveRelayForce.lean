import TorusFiveRelayRate
namespace Torus.Duplex.Ridge.Relay
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Extension

def check (q p a b:ℕ) := 2^a < p+1+(q-1)*meetFloor q b (p+1)

theorem labels (big:23≤q) [Fact q.Prime] (ht:3≤t) (h:Labels (2*q) (2^a*q^(b+1)) t) :
    t+(q-1)*meetFloor q b t ≤ 2^a := by
  have c := (Nat.coprime_primes Nat.prime_two (Fact.out:q.Prime)).mpr (by omega)
  obtain ⟨F⟩ := from_labels c ht h
  exact F.pressure (by omega) (F.higher_rate big)

theorem low (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:check q p a b) : tau (2*q*p) (2^a*q^(b+1)*p) ≠ 2*q*(p+1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  exact Nat.not_le_of_lt short (labels big (by omega:3≤p+1)
    ((hit_iff hp hq (by omega) large).mp h))

theorem divides (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:check q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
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


theorem exact_at (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:check q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)) :=
  Nat.dvd_antisymm (ceiling hp hq (by omega) large sa sb) (divides hp hq big large short sa sb)

theorem least_at (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (short:check q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    IsLeast {M | SetPeriod (2*q*p) M} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀M, SetPeriod (2*q*p) M → p^2*(2^(a+1)*q^(b+2))∣M := by
  have hm : 1<2*q*p := one_lt_mul_of_lt_of_le (by omega) hp.one_lt.le
  have H := closed_all_widths (2*q*p) hm
  rwa [detFormula_eq,exact_at hp hq big large short sa sb] at H


def test (q p:ℕ):=check q p (widthBits q p-1) (prefixBits q p)

theorem least (hp:p.Prime) (hq:q.Prime) (big:23≤q) (large:12*q+4≤p)
    (test:test q p) :
    IsLeast {M | SetPeriod (2*q*p) M} (answer q p) ∧
    ∀M, SetPeriod (2*q*p) M → answer q p∣M := by
  have g : 0<widthBits q p := Nat.clog_pos Nat.prime_two.one_lt
    (one_lt_mul_of_lt_of_le hq.one_lt (by omega))
  have e : widthBits q p-1+1=widthBits q p := Nat.sub_add_cancel g
  have h : q*(p+1)≤2^(widthBits q p-1+1) := by
    rw [e];exact Nat.le_pow_clog Nat.prime_two.one_lt _
  have s : p+1≤q^prefixBits q p := Nat.le_pow_clog hq.one_lt _
  have H := least_at hp hq big large test h s
  rw [e] at H
  exact H

#print axioms least_at
#print axioms least
end Torus.Duplex.Ridge.Relay
