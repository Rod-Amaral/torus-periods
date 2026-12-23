import TorusFiveBridgeHeavy
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

theorem obstruction (odd : 2<q) (gap : 4*q≤p) (cost : Test q p) :
    tau (q*p) (q^2*p)≠q*(p+1) := by
  intro e
  have hp := Tree.prime p
  have hq := Tree.prime q
  have ex := tau_spec (Nat.mul_pos hq.pos hp.pos) (Nat.mul_pos (Nat.pow_pos hq.pos (n:=2)) hp.pos)
  rw [e] at ex
  obtain ⟨g,cap⟩ := ex
  have H : Board q p g := ⟨odd,by omega,Fintype.card_fin _,cap⟩
  obtain ⟨u,hu⟩ := H.heavy gap
  exact Nat.not_lt_of_ge (H.light cost u) hu

theorem jump (odd : 2<q) (odd' : 2<p) (ne : q≠p) (le : 2*q≤p^2)
    (lt : tau (q*p) (q*p^2)≠p*(q+1)) :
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
  have e := ((eq 2).mpr (by omega)).up hp hq.pos hq.pos
    (co.mul_left co) size le_rfl
  rw [pow_one,plane q hq odd] at e
  exact lt e

theorem from_test (odd : 2<q) (far : 2*q<p) (ok : 2*p≤q^2)
    (lt : tau (q*p) (q^2*p)≠q*(p+1)) : exactFormula (q*p)=q^3*p^2 := by
  have hp := Tree.prime p
  have hq := Tree.prime q
  have pq : q<p := by omega
  have co := (Nat.coprime_primes hq hp).mpr pq.ne
  rw [mul_comm q p,mul_comm (q^2)] at lt
  have w := jump (odd.trans pq) odd pq.ne' ok lt
  rw [mul_comm p q] at w
  have exp : (q*p).factorization p=1 := by
    rw [Nat.factorization_mul hq.ne_zero hp.ne_zero,add_apply,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp co.symm)]
  have compl : ordCompl[p] (q*p) = q := by rw [exp,pow_one,Nat.mul_div_cancel _ hp.pos]
  have v := prime_exponent (odd.trans pq) exp (by rw [compl];exact far.le) (Nat.mul_pos hq.pos hp.pos)
  have primes : (q*p).primeFactors={q,p} := by
    rw [Nat.primeFactors_mul hq.ne_zero hp.ne_zero,hq.primeFactors,hp.primeFactors,singleton_union]
  rw [exactFormula,primes,prod_insert (by simpa using pq.ne),prod_singleton,v,w]

#print axioms obstruction
#print axioms from_test
end Torus.Bridge
