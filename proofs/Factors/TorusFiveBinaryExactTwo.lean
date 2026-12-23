import TorusFiveBinarySeed
import TorusFiveRepeatRange

namespace Torus.BinaryLift
variable {p b a : ℕ}

theorem mixed_full (hp : p.Prime) (large : 4≤p) (enough : p≤2^b) (ha : 0<a) :
    tau (p*2^a) (p^2*2^(2*a-2+b)) = 2*(p*2^a) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨F,d,cap,key⟩ := seed hp large enough
  have co := (Nat.coprime_primes hp Nat.prime_two).mpr (show p≠2 by omega)
  have f := lift (co.mul_left (co.pow_left 2)) cap key j
  rw [show b+2*j=2*(j+1)-2+b by omega,show 4*p*2^j=2*(p*2^(j+1)) by ring] at f
  exact le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos hp.pos (by positivity)) f)

theorem binary_amplify (ha : 0<a) (hp : p.Prime) (large : 4≤p) :
    Amplifies p 2 a (2*a-2+Nat.clog 2 (p+1)) := by
  have odd : 2<p := by omega
  have co := (Nat.coprime_primes hp Nat.prime_two).mpr odd.ne'
  have pp : period p = p^2 := by
    have h : ordCompl[p] p = 1 := by rw [hp.factorization_self,pow_one,Nat.div_self hp.pos]
    rw [period,hp.primeFactors,Finset.prod_singleton,threshold,h,mul_one,
      Nat.clog_eq_one le_rfl hp.two_le,cost,hp.factorization_self,ite_eq_right odd.ne']
  have haveRoom := Nat.le_pow_clog Nat.prime_two.one_lt (p+1)
  have dp := Nat.clog_pos Nat.prime_two.one_lt (by omega : 1<p+1)
  have prod (s : ℕ) (pos : 0<s) (cop : Nat.Coprime (p*s) 2) (sm : tau p s ≤ p+1) :
      tau (p*2^a) (s*2^(2*a-2+Nat.clog 2 (p+1))) = 2^a*tau p s := by
    have e : tau (2^a) (2^(2*a-1))=2*2^a := by
      apply (power_full_iff Nat.prime_two ha).mpr
      rw [formula_binary a ha,Nat.factorization_pow_self Nat.prime_two]
    have room : tau p s ≤ 2^(Nat.clog 2 (p+1)-1+1) := by
      rw [Nat.sub_add_cancel dp]
      exact sm.trans haveRoom
    have w := Transfer.product p s a (2*a-1) (Nat.clog 2 (p+1)-1) ha hp.pos pos cop room e
    rwa [show 2*a-1+(Nat.clog 2 (p+1)-1) = 2*a-2+Nat.clog 2 (p+1) by omega] at w
  intro s hs
  rw [pp] at hs
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hs).1
  subst s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [pow_zero]
    exact prod 1 Nat.one_pos (by simpa using co) (by rw [one_column hp.pos];omega)
  · rw [pow_one]
    exact prod p hp.pos (co.mul_left co) (plane p hp odd).le
  rw [mixed_full hp large ((Nat.le_succ p).trans haveRoom) ha,maximal hp odd]
  ring

theorem upper (ha : 0<a) (hp : p.Prime) (large : 4≤p) :
    (exactFormula (2^a*p)).factorization 2 ≤ 2*a-2+Nat.clog 2 (p+1) := by
  have hm := (Nat.one_lt_pow ha.ne' Nat.prime_two.one_lt).trans_le
    (Nat.le_mul_of_pos_right (2^a) hp.pos)
  have co := (Nat.coprime_primes hp Nat.prime_two).mpr (show p≠2 by omega)
  obtain ⟨per,least⟩ := formula_period _ hm
  exact (amplification_iff Nat.prime_two hp.pos ha co (by rwa [Nat.mul_comm])
    (show IsPeriod (p*2^a) (exactFormula (2^a*p)) by rw [Nat.mul_comm p]; exact per.1)
    (by rw [Nat.mul_comm p]; exact least)).mp (binary_amplify ha hp large)

theorem exact_two (ha : 0<a) (hp : p.Prime) (big : 17≤p) :
    (exactFormula (2^a*p)).factorization 2 = 2*a-2+Nat.clog 2 (p+1) :=
  le_antisymm (upper ha hp (by omega)) (binary_lower ha hp big)

#print axioms mixed_full
#print axioms binary_amplify
#print axioms exact_two
end Torus.BinaryLift
