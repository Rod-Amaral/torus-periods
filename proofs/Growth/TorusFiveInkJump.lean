import TorusFiveInkHeights
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

open Ridge Extension
variable {p q j k:ℕ}

theorem jump_pair (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (L:tau (2*q*p) (2^a*q^(b+1)*p) ≠ 2*q*(p+1))
    (ub:p+1≤2^a) (H:tau (2*q*p) (2^(a+1)*q^(b+1)*p) = 2*q*(p+1)) (sb:p+1≤q^b) :
    p^2*(2^(a+1)*q^(b+2))∣exactFormula (2*q*p) := by
  have qa : 2*(p+1)≤q*(p+1) := Nat.mul_le_mul_right _ odd.le
  have uq : 2*(p+1)≤q^(b+1) := by rw [pow_succ'];exact qa.trans (Nat.mul_le_mul_left q sb)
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




theorem jump_cost (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (test:Criterion q p b k) (lo:p+1≤2^a) (mid:2^a<k) (hi:k≤2^(a+1)) (sb:p+1≤q^b) :
    p^2*(2^(a+1)*q^(b+2))∣exactFormula (2*q*p) :=
  jump_pair hp hq odd large (fun h => mid.not_ge ((test a).mp h)) lo ((test _).mpr hi) sb

theorem between13 (hp:p.Prime) (big:160≤p) (hv:p+1≤13^b) (tight:13^b<p+7)
    (lo:p+1≤2^a) (mid:2^a<cost p b) (hi:cost p b≤2^(a+1))
    (top:13*(p+1)≤2^(a+2)) :
    exactFormula (26*p)=p^2*(2^(a+1)*13^(b+2)) ∨
    exactFormula (26*p)=p^2*(2^(a+2)*13^(b+2)) := by
  have l:=jump_cost hp (q:=13) (by decide) (by decide) big (at13 hp big hv tight) lo mid hi hv
  have h:=ceiling hp (q:=13) (by decide) (by decide) big top hv
  obtain ⟨d,E⟩:=l
  rw [E,show p^2*(2^(a+2)*13^(b+2))=p^2*(2^(a+1)*13^(b+2))*2 by rw [pow_succ 2 (a+1)];ring] at h
  have :=hp.pos
  have dd:=(Nat.dvd_prime Nat.prime_two).mp ((mul_dvd_mul_iff_left (by positivity:p^2*(2^(a+1)*13^(b+2))≠0)).mp h)
  change exactFormula (2*13*p) = _ ∨ exactFormula (2*13*p) = _
  rw [E]
  rcases dd with rfl|rfl
  · left;ring
  · right;rw [pow_succ 2 (a+1)];ring

#print axioms jump_cost
#print axioms between13

end Torus.Duplex.Gem
