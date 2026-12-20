import TorusLinearPrime
import TorusShortCubes

/-! Explicit corollaries of the product formula. -/
namespace Torus.Linear
variable {q a p : ℕ}

theorem binary (ha : 0 < a) (hp : p.Prime) (minp : 29 ≤ p) (large : 2*2^a < p) :
    exactFormula (2^a*p) = 2^(2*a-1) * 2^(Nat.clog 2 (p+1)-1) * p^2 := by
  rw [formula Nat.prime_two ha hp (.inl ⟨rfl,minp⟩) large,formula_binary a ha]

theorem square (hq : q.Prime) (odd : 2 < q) (hp : p.Prime) (big : 20*q-4 ≤ p) (large : 2*q^2 < p) :
    exactFormula (q^2*p) = q^5 * q^(Nat.clog q (p+1)-1) * p^2 := by
  rw [formula hq (by decide : 0 < 2) hp (.inr big) large,formula_odd_square q hq odd]

theorem cube (hq : q.Prime) (odd : 2 < q) (ne : q ≠ 5) (hp : p.Prime) (big : 20*q-4 ≤ p) (large : 2*q^3 < p) :
    exactFormula (q^3*p) = q^7 * q^(Nat.clog q (p+1)-1) * p^2 := by
  rw [formula hq (by decide : 0 < 3) hp (.inr big) large]
  have e : exactFormula (q^3) = q^7 := by
    by_cases h : 7 ≤ q
    · exact formula_prime_cube hq h
    have q3 : q = 3 := by
      have n4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hq
      have n6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hq
      omega
    subst q
    exact Short.width27
  rw [e]

/-- Even with very large a, there is at most one unresolved power of q. -/
theorem one_gap (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (range : Range q p) :
    let k := (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1)
    (exactFormula (q^a*p)).factorization q = k ∨
      (exactFormula (q^a*p)).factorization q = k+1 := by
  intro k
  have lt := smaller hq range
  have co := (Nat.coprime_primes hp hq).mpr lt.ne'
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right (q^a) hp.pos)
  obtain ⟨h,least⟩ := formula_period _ hm
  have bound : 2*p ≤ q^(Nat.clog q (p+1)+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hq.two_le ((Nat.le_succ p).trans (Nat.le_pow_clog hq.one_lt _))
  have full := (power_full_iff hq ha).mpr le_rfl
  have high := (amplification_iff hq hp.pos ha co (by rwa [Nat.mul_comm])
    (show IsPeriod (p*q^a) (exactFormula (q^a*p)) by rw [Nat.mul_comm p]; exact h.1)
    (by rw [Nat.mul_comm p]; exact least)).mp (transfer_amplifies hq ha hp.pos co bound full)
  have low := lower hq ha hp range
  unfold k
  omega

theorem width531 : exactFormula 531 = 22838841 := by
  have v := square (q:=3) (p:=59) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide)
  rw [show Nat.clog 3 (59+1) = 4 by decide] at v
  exact v

theorem width1593 : exactFormula 1593 = 205549569 := by
  have v := cube (q:=3) (p:=59) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
  rw [show Nat.clog 3 (59+1) = 4 by decide] at v
  exact v

theorem width2425 : exactFormula 2425 = 735078125 := by
  have v := square (q:=5) (p:=97) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide)
  rw [show Nat.clog 5 (97+1) = 3 by decide] at v
  exact v

theorem width6713 : exactFormula 6713 = 15457078567 := by
  have v := square (q:=7) (p:=137) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide)
  rw [show Nat.clog 7 (137+1) = 3 by decide] at v
  exact v

theorem width237013 : exactFormula 237013 = 134876564367769 := by
  have v := cube (q:=7) (p:=691) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
  rw [show Nat.clog 7 (691+1) = 4 by decide] at v
  exact v

theorem width30371 : exactFormula 30371 = 1227711260171 := by
  have v := square (q:=11) (p:=251) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide) (by decide)
  rw [show Nat.clog 11 (251+1) = 3 by decide] at v
  exact v

theorem width10511 : exactFormula 10511 = 2541065783 := by
  have v := formula (q:=23) (p:=457) (a:=1) (by decide +kernel) (by decide) (by decide +kernel)
    (.inr (by decide)) (by decide)
  rw [pow_one, formula_odd_prime 23 (by decide +kernel) (by decide)] at v
  rw [show Nat.clog 23 (457+1) = 2 by decide] at v
  exact v

#print axioms square
#print axioms cube
#print axioms one_gap
#print axioms width531
#print axioms width1593
#print axioms width2425
#print axioms width6713
#print axioms width237013
#print axioms width30371
#print axioms width10511
end Torus.Linear
