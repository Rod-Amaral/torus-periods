import TorusRepeatPrime
import TorusShortCubes

/-! Explicit corollaries of the product formula. -/
namespace Torus.Repeat
variable {q a p : ℕ}

theorem binary (ha : 0 < a) (hp : p.Prime) (minp : 29 ≤ p) (large : 2*2^a < p) :
    exactFormula (2^a*p) = 2^(2*a-1) * 2^(Nat.clog 2 (p+1)-1) * p^2 := by
  rw [formula Nat.prime_two ha hp (.inl ⟨rfl,minp⟩) large,formula_binary a ha]

theorem square (hq : q.Prime) (odd : 2 < q) (hp : p.Prime) (big : 8*q^3 < p) :
    exactFormula (q^2*p) = q^5 * q^(Nat.clog q (p+1)-1) * p^2 := by
  have lo : q^2 ≤ q^3 := Nat.pow_le_pow_right hq.pos (by decide)
  rw [formula hq (by decide : 0 < 2) hp (.inr ⟨odd,big⟩) (by omega),formula_odd_square q hq odd]

theorem cube (hq : q.Prime) (odd : 2 < q) (ne : q ≠ 5) (hp : p.Prime) (big : 8*q^3 < p) :
    exactFormula (q^3*p) = q^7 * q^(Nat.clog q (p+1)-1) * p^2 := by
  rw [formula hq (by decide : 0 < 3) hp (.inr ⟨odd,big⟩) (by omega)]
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
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) :
    let k := (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1)
    (exactFormula (q^a*p)).factorization q = k ∨
      (exactFormula (q^a*p)).factorization q = k+1 := by
  intro k
  have lt : q < p := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) q
    omega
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

theorem width116 : exactFormula 116 = 107648 := by
  have v := binary (a:=2) (p:=29) (by decide) (by decide) (by decide) (by decide)
  rw [show Nat.clog 2 (29+1) = 5 by decide] at v
  exact v

theorem width232 : exactFormula 232 = 430592 := by
  have v := binary (a:=3) (p:=29) (by decide) (by decide) (by decide) (by decide)
  rw [show Nat.clog 2 (29+1) = 5 by decide] at v
  exact v

theorem width2007 : exactFormula 2007 = 978815907 := by
  have v := square (q:=3) (p:=223) (by decide) (by decide) (by decide +kernel) (by decide)
  rw [show Nat.clog 3 (223+1) = 5 by decide] at v
  exact v

theorem width6021 : exactFormula 6021 = 8809343163 := by
  have v := cube (q:=3) (p:=223) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  rw [show Nat.clog 3 (223+1) = 5 by decide] at v
  exact v

#print axioms binary
#print axioms square
#print axioms cube
#print axioms one_gap
#print axioms width116
#print axioms width232
#print axioms width2007
#print axioms width6021
end Torus.Repeat
