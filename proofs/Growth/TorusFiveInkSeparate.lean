import TorusFiveInkBuild
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

open Ridge Extension
variable {p q j:ℕ}

theorem second_bound (hp:p.Prime) (big:28≤p) :
    tau (2*p) (2^a*p) = 2*(p+1) ↔ Nat.clog 2 (p+1)≤a := by
  have g := Linear.sharp Nat.prime_two Nat.one_pos hp (Or.inr (by omega)) a
  rw [formula_binary 1 Nat.one_pos,Nat.factorization_pow_self Nat.prime_two,pow_one] at g
  have := Nat.clog_pos (by decide:1<2) (show 1<p+1 by omega)
  omega

theorem necessary (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (h:tau (2*q*p) (2^a*q^j*p)=2*q*(p+1)) :
    Nat.clog 2 (p+1)≤a ∧ Nat.clog q (p+1)+1≤j := by
  have P:=hp.pos
  have Q:=hq.pos
  have PQ:=(Nat.coprime_primes hp hq).mpr (by omega)
  have PT:=(Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have TQ:=(Nat.coprime_primes Nat.prime_two hq).mpr odd.ne
  have x := amplify_bound Nat.prime_two (show 0<q*p by positivity) (by positivity)
    ((TQ.symm.mul_left PT).mul_left ((TQ.symm.pow_left j).mul_left PT)) 1 a
  have y := amplify_bound hq (show 0<2*p by omega) (by positivity)
    ((TQ.mul_left PQ).mul_left ((TQ.pow_left a).mul_left PQ)) 1 j
  rw [pow_one,show q*p*2=2*q*p by ring,show q^j*p*2^a=2^a*q^j*p by ring,h] at x
  rw [pow_one,show 2*p*q=2*q*p by ring,show 2^a*p*q^j=2^a*q^j*p by ring,h] at y
  have g := Linear.sharp hq Nat.one_pos hp (Or.inr large) j
  rw [pow_one,formula_odd_prime q hq odd,Nat.factorization_pow_self hq] at g
  have := Nat.clog_pos hq.one_lt (show 1<p+1 by omega)
  rw [←second_bound hp (by omega)]
  constructor
  · apply le_antisymm (primeBound Nat.prime_two hp (by omega))
    apply le_of_mul_le_mul_left _ Q
    rw [show q*(2*(p+1))=2*q*(p+1) by ring]
    exact y
  · have E:tau (q*p) (q^j*p)=q*(p+1):=by
      apply le_antisymm (primeBound hq hp (by omega))
      rw [mul_assoc 2 q (p+1)] at x
      omega
    omega

theorem separate (hq:q.Prime) (odd:2<q) (hp:p.Prime) (hn:0<n) (cn:p.Coprime n) :
    tau ((2*q)*p) (n*p) = tau ((2*q)*p) (2^(n.factorization 2)*q^(n.factorization q)*p) := by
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
  have := hq.pos
  exact strip _ _ _ (by positivity) (by positivity) hw
    ((six.mul_left last).mul_left (((two.pow_left _).mul_left (three.pow_left _)).mul_left last))

theorem divides (hq:q.Prime) (odd:2<q) (hn:0<n) (a b:ℕ) :
    2^a*q^b∣n ↔ a≤n.factorization 2 ∧ b≤n.factorization q := by
  rw [←Nat.prime_two.pow_dvd_iff_le_factorization hn.ne',
    ←hq.pow_dvd_iff_le_factorization hn.ne']
  exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
    fun h => ((((Nat.coprime_primes Nat.prime_two hq).mpr odd.ne : Nat.Coprime 2 q).pow_left a).pow_right b).mul_dvd_of_dvd_of_dvd h.1 h.2⟩


#print axioms necessary

end Torus.Duplex.Gem
