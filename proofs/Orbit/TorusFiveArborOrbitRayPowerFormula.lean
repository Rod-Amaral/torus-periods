import TorusFiveArborOrbitRayPowerJump
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem power_bracket (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (low:q^b<p+1) (high:2*(p+1)≤q^(b+1)) (room:q*(p+1)≤2^(a+1)):
    p^2*(2^(Nat.clog 2 (p+1))*q^(b+2))∣exactFormula (2*q*p) ∧
    exactFormula (2*q*p)∣p^2*(2^(a+1)*q^(b+2)):=by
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
  have c := (Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mpr room
  have h := (Nat.clog_le_iff_le_pow hq.one_lt).mpr high
  have y:b<Nat.clog q (p+1):=by
    by_contra! R
    exact low.not_ge ((Nat.clog_le_iff_le_pow hq.one_lt).mp R)
  constructor
  · rw [Extension.lo,factors hq,prod_pair odd.ne,u,v] at L
    exact dvd_trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega))
      (pow_dvd_pow _ (by omega)))) L
  apply H.trans
  rw [hi,factors hq,prod_pair odd.ne,u,v,f,g,pow_one,pow_one,Nat.mul_div_cancel_left _ (by decide:0<2),
    Nat.mul_div_cancel _ hq.pos]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))

theorem power_formula (P:p.Prime) (Q:q.Prime) (big:17≤q) (large:12*q+4≤p)
    (low:0<b) (hi:q^b<p+1) (W:separation q p (missed q p b)) (Z:failAt q p a b)
    (high:2*(p+1)≤q^(b+1)) (room:q*(p+1)≤2^(a+1)):
    exactFormula (2*q*p)=p^2*(2^(a+1)*q^(b+2)):=by
  obtain ⟨B,C⟩:=power_bracket P Q (by omega) large hi high room
  have X:0<q*p:=Nat.mul_pos Q.pos P.pos
  have T:=formula_period (2*q*p) (by rw [mul_assoc];omega)
  have D:=power_jump P Q big large low hi W Z T.1.1
  have V:2^(a+1)∣exactFormula (2*q*p):=
    (Nat.prime_two.pow_dvd_iff_le_factorization T.1.1.1.ne').mpr D
  have Y:p^2*q^(b+2)∣exactFormula (2*q*p):=by
    apply dvd_trans _ B
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left ..)
  have U:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have G:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  apply Nat.dvd_antisymm C
  rw [mul_left_comm _ (2^(a+1))]
  exact (((U.pow_right _).mul_right (G.pow_right _)).pow_left _).mul_dvd_of_dvd_of_dvd V Y

end Torus.Duplex.Ridge.Palette
