import TorusFiveArborOrbitRayReliefIndex
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


def lower_product (q p:ℕ):=p^2*(2^(Nat.clog 2 (p+1))*q^(Nat.clog q (p+1)+1))

theorem fixed_bracket (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p):
    lower_product q p∣exactFormula (2*q*p) ∧ exactFormula (2*q*p)∣upper_product q p:=by
  obtain ⟨L,H⟩:=sandwich (m:=2*q) (by omega) hp (by omega) (family hq odd large)
  have d := (Nat.coprime_primes Nat.prime_two hq).mpr odd.ne
  have f : (2*q).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hq.ne_zero,add_apply,Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp d)]
  have g : (2*q).factorization q = 1 := by
    rw [Nat.factorization_mul (by decide) hq.ne_zero,add_apply,hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp d.symm),zero_add]
  have u : component (2*q) 2=1 := by
    rw [component,f,formula_binary 1 Nat.one_pos,Nat.factorization_pow_self Nat.prime_two]
  have v : component (2*q) q=2 := by
    rw [component,g,pow_one,formula_odd_prime _ hq odd,Nat.factorization_pow_self hq]
  have Z:=Nat.clog_pos hq.one_lt (show 1<p+1 by omega)
  have V:=Nat.clog_pos Nat.prime_two.one_lt (show 1<p+1 by omega)
  constructor
  · rw [Extension.lo,factors hq,prod_pair odd.ne,u,v] at L
    exact dvd_trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega))
      (pow_dvd_pow _ (by omega)))) L
  apply H.trans
  rw [hi,factors hq,prod_pair odd.ne,u,v,f,g,pow_one,pow_one,Nat.mul_div_cancel_left _ (by decide:0<2),
    Nat.mul_div_cancel _ hq.pos]
  have X:=Nat.clog_pos hq.one_lt (show 1<2*(p+1) by omega)
  have Y:=Nat.clog_pos Nat.prime_two.one_lt (show 1<q*(p+1) by nlinarith)
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))

theorem EdgeData.tight (E:EdgeData q p a b):exactFormula (2*q*p)=upper_product q p:=by
  have P:=E.prime
  have Q:=E.qprime
  have :=E.big
  apply Nat.dvd_antisymm (fixed_bracket P Q (by omega) E.large).2
  rw [power_formula P Q E.big E.large E.low E.hi E.W E.Z E.high E.room]
  have X:=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr E.room
  have Y:=(Nat.clog_le_iff_le_pow Q.one_lt).mpr E.high
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ X) (pow_dvd_pow _ (by omega)))

end Torus.Duplex.Ridge.Palette
