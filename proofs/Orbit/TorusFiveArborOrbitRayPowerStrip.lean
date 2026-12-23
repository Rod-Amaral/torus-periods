import TorusFiveArborOrbitRayPowerLeast
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem power_strip (hp:p.Prime) (hq:q.Prime) (odd:2<q) (hn:0<n) (cn:p.Coprime n) :
    tau (2*q*p) (n*p) = tau (2*q*p) (2^(n.factorization 2)*q^(n.factorization q)*p) := by
  let v := ordCompl[2] n
  let w := ordCompl[q] v
  have hv : 0<v := Nat.ordCompl_pos 2 hn.ne'
  have hw : 0<w := Nat.ordCompl_pos q hv.ne'
  have three := Nat.coprime_ordCompl hq hv.ne'
  change Nat.Coprime q w at three
  have two : Nat.Coprime 2 w :=
    (Nat.coprime_ordCompl Nat.prime_two hn.ne').of_dvd_right (Nat.ordCompl_dvd v q)
  have last : p.Coprime w := cn.of_dvd_right ((Nat.ordCompl_dvd v q).trans (Nat.ordCompl_dvd n 2))
  have g : v.factorization q=n.factorization q := by
    have nd : ¬q∣2^(n.factorization 2) :=
      hq.coprime_iff_not_dvd.mp (((Nat.coprime_primes hq Nat.prime_two).mpr odd.ne' : Nat.Coprime q 2).pow_right _)
    unfold v
    rw [Nat.factorization_div (Nat.ordProj_dvd n 2),Finsupp.tsub_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,Nat.sub_zero]
  have e : q^(n.factorization q)*w=v := by
    rw [←g];exact Nat.ordProj_mul_ordCompl_eq_self v q
  have t : 2^(n.factorization 2)*q^(n.factorization q)*p*w=n*p := by
    rw [mul_right_comm _ p w,mul_assoc _ (q^_) w,e,Nat.ordProj_mul_ordCompl_eq_self]
  have six : Nat.Coprime (2*q) w := two.mul_left three
  rw [←t]
  have := hp.pos
  have :=hq.pos
  exact strip _ _ _ (by positivity) (by positivity) hw
    ((six.mul_left last).mul_left (((two.pow_left _).mul_left (three.pow_left _)).mul_left last))

theorem power_hit (P:p.Prime) (Q:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (hi:q^b<p+1) (high:2*(p+1)≤q^(b+1)) (hn:0<n) (cn:p.Coprime n):
    tau (2*q*p) (n*p)=2*q*(p+1) ↔ 2^(Nat.clog 2 (p+1))*q^(b+2)∣n:=by
  rw [power_strip P Q odd hn cn,peak_condition P Q odd large hi high,
    ←Nat.prime_two.pow_dvd_iff_le_factorization hn.ne',
    ←Q.pow_dvd_iff_le_factorization hn.ne']
  have D:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr odd.ne
  exact ⟨fun h=>((D.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd h.1 h.2,
    fun h=>⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩

end Torus.Duplex.Ridge.Palette
