import TorusFiveRidgeForce
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Extension
theorem ceiling (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    exactFormula (2*q*p)∣p^2*(2^(a+1)*q^(b+2)) := by
  have H := (sandwich (m:=2*q) (by omega) hp (by omega) (family hq odd large)).2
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
  have c := (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr sa
  have h : Nat.clog q (2*(p+1))≤b+1 := by
    apply (Nat.clog_le_iff_le_pow hq.one_lt).mpr
    rw [pow_succ']
    exact Nat.mul_le_mul odd.le sb
  apply H.trans
  rw [hi,factors hq,prod_pair odd.ne,u,v,f,g,pow_one,pow_one,Nat.mul_div_cancel_left _ (by decide:0<2),
    Nat.mul_div_cancel _ hq.pos]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))

theorem exact_at (hp:p.Prime) (hq:q.Prime) (big:89≤q) (large:12*q+4≤p)
    (short:Short q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)) :=
  Nat.dvd_antisymm (ceiling hp hq (by omega) large sa sb) (divides hp hq big large short sa sb)

theorem least_at (hp:p.Prime) (hq:q.Prime) (big:89≤q) (large:12*q+4≤p)
    (short:Short q p a b) (sa:q*(p+1)≤2^(a+1)) (sb:p+1≤q^b) :
    IsLeast {M | SetPeriod (2*q*p) M} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀M, SetPeriod (2*q*p) M → p^2*(2^(a+1)*q^(b+2))∣M := by
  have hm : 1<2*q*p := one_lt_mul_of_lt_of_le (by omega) hp.one_lt.le
  have H := closed_all_widths (2*q*p) hm
  rwa [detFormula_eq,exact_at hp hq big large short sa sb] at H

#print axioms least_at
end Torus.Duplex.Ridge
