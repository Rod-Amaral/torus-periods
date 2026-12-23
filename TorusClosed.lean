import TorusMinors
import TorusFormula

/-!
# Least period by a finite expression in the width

The right side uses primes, divisors, integer gcds, determinants, finite
sums and products, and comparisons. Inclusion-exclusion encodes an exhaustive test.
-/
namespace Torus
open Sieve Minors

/-- Inclusion-exclusion over indexed rows. Reversal only changes row order. -/
def minorCount (u v k : ℕ) : ℤ :=
  ((rows k (u.lcm v)).sublists'.map fun t =>
    (-1:ℤ)^t.length * ((delta u t.reverse:ℤ) * delta v t.reverse)).sum

theorem minorCount_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    minorCount u v k = count u v k := by
  simp only [minorCount,count,signed_sum,List.append_nil,delta_eq_kernel hu,delta_eq_kernel hv]

def minorDefect (r p a b : ℕ) : ℕ :=
  ∑ s ∈ (period r).divisors, ∑ k ∈ Finset.range (2*r+1),
    if b < Nat.clog p k + cost p a ∧ 0 < minorCount r s k ∧
        ¬ 0 < minorCount (r*p^a) (s*p^b) (p^a*k) then 1 else 0

theorem minorDefect_eq {r p : ℕ} (hr : 0 < r) (hp : 0 < p) (a b : ℕ) :
    minorDefect r p a b = defect r p a b := by
  unfold minorDefect defect
  apply Finset.sum_congr rfl
  intro s hs
  have pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs).1 (period_pos r)
  simp only [minorCount_eq hr pos,
    minorCount_eq (Nat.mul_pos hr (Nat.pow_pos hp)) (Nat.mul_pos pos (Nat.pow_pos hp))]

/-- Finite determinant test for the least period at every width > 1. -/
def detFormula (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (
    let a := m.factorization p
    let F := floorExp p a
    F + ∑ i ∈ Finset.range (threshold m p - F),
      if 0 < minorDefect (ordCompl[p] m) p a (F+i) then 1 else 0)

theorem detFormula_eq (m : ℕ) : detFormula m = exactFormula m := by
  unfold detFormula exactFormula
  apply Finset.prod_congr rfl
  intro p h
  obtain ⟨hp,_,hm⟩ := Nat.mem_primeFactors.mp h
  simp only [exponent,minorDefect_eq (Nat.ordCompl_pos p hm) hp.pos]

#print axioms detFormula_eq
end Torus
