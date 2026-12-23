import TorusFiveBandDensity
namespace Torus.Duplex.Density
open Finset
variable {a b d m n k p q t j r l X Y C:ℕ}

open Filter

def factor (q:ℕ) := if q=3 then 31104 else 64*q

theorem positive_fraction (g:q=3 ∨ 89≤q) :
    ∀ᶠ X:ℕ in atTop,X.primeCounting≤factor q*(covered q X).card := by
  rcases g with rfl|b
  · exact three_primes
  unfold factor
  rw [ite_eq_right (by omega:q≠3)]
  exact large_primes b

theorem unbounded (hq:q.Prime) (g:q=3 ∨ 89≤q) (N:ℕ) :
    ∃p:ℕ,N<p ∧ p.Prime ∧ Test q p ∧
      IsLeast {M | SetPeriod (2*q*p) M} (value q p) ∧
      ∀M, SetPeriod (2*q*p) M → value q p∣M := by
  obtain ⟨X,h,k⟩ := ((positive_fraction g).and
    (Nat.tendsto_primeCounting.eventually (eventually_gt_atTop (factor q*N.primesLE.card)))).exists
  have more : N.primesLE.card < (covered q X).card := by
    by_contra! e
    exact k.not_ge (h.trans (Nat.mul_le_mul_left _ e))
  obtain ⟨p,hp,miss⟩ := exists_mem_notMem_of_card_lt_card more
  have pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  exact ⟨p,lt_of_not_ge (fun l => miss (Nat.mem_primesLE.mpr ⟨l,pr⟩)),pr,
    (mem_filter.mp hp).2,solved hq g hp⟩

#print axioms positive_fraction
#print axioms unbounded
end Torus.Duplex.Density
