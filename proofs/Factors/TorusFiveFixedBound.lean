import TorusFiveBigProduct
namespace Torus.Extension
open Finset
variable {m p q : ℕ}

def fixedBound (m : ℕ) := ∏ q ∈ m.primeFactors, q ^ Nat.clog q (ordCompl[q] m)

theorem log_bound (hq : q.Prime) (p r : ℕ) (hp : 0 < p) :
    Nat.clog q (r*(p+1))-1 ≤ (Nat.clog q (p+1)-1) + Nat.clog q r := by
  have pos : 0 < Nat.clog q (p+1) := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow hq.one_lt).mp h
    simp at this
    omega
  have h : Nat.clog q (r*(p+1)) ≤ Nat.clog q r + Nat.clog q (p+1) := by
    rw [Nat.clog_le_iff_le_pow hq.one_lt,pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog hq.one_lt _) (Nat.le_pow_clog hq.one_lt _)
  omega

theorem bound_factor (m : ℕ) (hp : p.Prime) : hi m p ∣ lo m p * fixedBound m := by
  rw [hi,lo,fixedBound,mul_assoc,← prod_mul_distrib]
  apply mul_dvd_mul_left
  apply prod_dvd_prod_of_dvd
  intro q hq
  have h := log_bound (Nat.mem_primeFactors.mp hq).1 p (ordCompl[q] m) hp.pos
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem finite_choices (hm : 0 < m) (hp : p.Prime) (large : 2*m < p)
    (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    ∃ d ∈ (fixedBound m).divisors, exactFormula (m*p) = lo m p * d := by
  obtain ⟨⟨d,hd⟩,high⟩ := sandwich hm hp large range
  have pos : 0 < lo m p := Nat.mul_pos (Nat.pow_pos hp.pos)
    (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ h => pow_ne_zero _ (Nat.mem_primeFactors.mp h).1.ne_zero))
  have ne : fixedBound m ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ h => pow_ne_zero _ (Nat.mem_primeFactors.mp h).1.ne_zero
  have dv := high.trans (bound_factor m hp)
  rw [hd] at dv
  exact ⟨d,Nat.mem_divisors.mpr ⟨(mul_dvd_mul_iff_left pos.ne').mp dv,ne⟩,hd⟩

#print axioms finite_choices
end Torus.Extension
