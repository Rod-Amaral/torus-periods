import TorusFiveStripObstruction
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

theorem prime_full (odd : 2<q) : tau q (q^2) = 2*q := by
  have e := power_full_iff (b:=2) (Tree.prime q) (Nat.one_pos)
  rw [pow_one, formula_odd_prime q (Tree.prime q) odd,Nat.factorization_pow_self (Tree.prime q)] at e
  exact e.mpr le_rfl

theorem jump (odd : 2<q) (odd' : 2<p) (ne : q≠p) (le : 2*q≤p^2)
    (lt : tau (q*p) (q^2*p^2)<2*(q*p)) :
    exponent (q*p) p = 3 := by
  have hq := Tree.prime q
  have hp := Tree.prime p
  have co := (Nat.coprime_primes hq hp).mpr ne
  have big := hp.one_lt.trans_le (Nat.le_mul_of_pos_left p hq.pos)
  have size : 1<q*p^1 := by rwa [pow_one]
  obtain ⟨per,least⟩ := formula_period _ big
  have period : IsPeriod (q*p^1) (exactFormula (q*p)) := by rw [pow_one];exact per.1
  have eq (b : ℕ) : Amplifies q p 1 b ↔ (exactFormula (q*p)).factorization p ≤ b :=
    amplification_iff hp hq.pos Nat.one_pos co size period (by rw [pow_one];exact least)
  have mem := Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left p q,(Nat.mul_pos hq.pos hp.pos).ne'⟩
  rw [exponent_eq big per.1 least mem]
  have upper : (exactFormula (q*p)).factorization p ≤ 3 :=
    (eq 3).mp (transfer_amplifies (b:=2) (k:=1) hp Nat.one_pos hq.pos co le
      (by rw [pow_one];exact prime_full odd'))
  by_contra bad
  have e := ((eq 2).mpr (by omega)).up hp hq.pos (Nat.pow_pos hq.pos (n:=2))
    (co.mul_left (co.pow_left 2)) size le_rfl
  rw [pow_one,prime_full odd] at e
  exact lt.ne (e.trans (by ring))

theorem formula (odd : 2<q) (lt : q<p) (near : p<2*q) (gap : Gap q p)
    (ok : 2*p≤q^2) : exactFormula (q*p)=(q*p)^3 := by
  have b := below odd lt near gap
  have large : 2*q≤p^2 := by nlinarith
  have v := jump odd (odd.trans lt) lt.ne large b
  rw [mul_comm q p,mul_comm (q^2)] at b
  have w := jump (odd.trans lt) odd lt.ne' ok b
  rw [mul_comm p q] at w
  have hp := Tree.prime p
  have hq := Tree.prime q
  have primes : (q*p).primeFactors={q,p} := by
    rw [Nat.primeFactors_mul hq.ne_zero hp.ne_zero,hq.primeFactors,hp.primeFactors,singleton_union]
  rw [exactFormula,primes,prod_insert (by simpa using lt.ne),prod_singleton,v,w,mul_pow]

#print axioms formula
end Torus.Strips
