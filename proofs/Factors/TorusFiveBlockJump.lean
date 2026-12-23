import TorusFiveBlockFull
import TorusFiveBinarySeed

namespace Torus.Block
open Pencil
variable {q a b c p : ℕ}

theorem exact_iff (hq : q.Prime) (ha : 0<a) (hp : p.Prime) (range : Linear.Range q p) :
    (exactFormula (q^a*p)).factorization q = heightIndex q a + (Nat.clog q (p+1)-1) ↔
      tau (p*q^a) (p^2*q^(heightIndex q a + (Nat.clog q (p+1)-1)))=2*(p*q^a) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have lt := Linear.smaller hq range
  have odd := hq.two_le.trans_lt lt
  have co := (Nat.coprime_primes hp hq).mpr lt.ne'
  have pp : period p = p^2 := by
    have h : ordCompl[p] p = 1 := by rw [hp.factorization_self,pow_one,Nat.div_self hp.pos]
    rw [period,hp.primeFactors,Finset.prod_singleton,threshold,h,mul_one,
      Nat.clog_eq_one le_rfl hp.two_le,cost,hp.factorization_self,ite_eq_right odd.ne']
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right (q^a) hp.pos)
  obtain ⟨per,least⟩ := formula_period _ hm
  let k := heightIndex q a + (Nat.clog q (p+1)-1)
  have iff : Amplifies p q a k ↔ (exactFormula (q^a*p)).factorization q ≤ k :=
    amplification_iff hq hp.pos ha co (by rwa [Nat.mul_comm])
      (show IsPeriod (p*q^a) (exactFormula (q^a*p)) by rw [Nat.mul_comm p]; exact per.1)
      (by rw [Nat.mul_comm p]; exact least)
  have dv : p^2 ∈ (period p).divisors := by
    rw [pp]
    exact Nat.mem_divisors.mpr ⟨dvd_refl _,pow_ne_zero _ hp.ne_zero⟩
  constructor
  · intro eq
    have r := iff.mpr eq.le _ dv
    rw [BinaryLift.maximal hp odd] at r
    rw [r]
    ring
  intro got
  refine le_antisymm (iff.mp ?_) (Linear.lower hq ha hp range)
  intro s hs
  rw [pp] at hs
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hs).1
  subst s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [pow_zero]
    have top : tau (q^a) (q^k)=2*q^a := (power_full_iff hq ha).mpr (Nat.le_add_right _ _)
    exact Transfer.product p 1 a k 0 ha hp.pos Nat.one_pos
      (by simpa using co) (by rw [one_column hp.pos,pow_one]; exact hq.two_le) top
  · rw [pow_one,plane p hp odd,Nat.mul_comm p (q^a),Nat.mul_comm p (q^k)]
    exact (Linear.sharp hq ha hp range k).mpr le_rfl
  unfold k
  rw [BinaryLift.maximal hp odd,got]
  ring

theorem jump [Fact q.Prime] (A : Seed q b c) (ha : 0<a) (hp : p.Prime)
    (range : Linear.Range q p) (many : 2*q^b ≤ p)
    (eq : heightIndex q (b+a) = c+heightIndex q a) :
    (exactFormula (q^(b+a)*p)).factorization q = heightIndex q (b+a)+(Nat.clog q (p+1)-1) := by
  have hq := Tree.prime q
  have lt := Linear.smaller hq range
  have room := Nat.le_pow_clog hq.one_lt (p+1)
  have bk : b≤Nat.clog q (p+1) := (Nat.pow_le_pow_iff_right hq.one_lt).mp (by omega)
  rw [exact_iff hq (by omega : 0<b+a) hp range,eq]
  exact full A ha hp (hq.two_le.trans_lt lt) ((Nat.coprime_primes hp hq).mpr lt.ne')
    many bk ((Nat.le_succ p).trans room)

#print axioms exact_iff
#print axioms jump
end Torus.Block
