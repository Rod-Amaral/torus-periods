import TorusFiveMeldRange
import TorusFiveBandInfinite
namespace Torus.Duplex.Density.Meld
open Finset
variable {a b d m n k p q t j r l X Y C:ℕ}

open Filter

theorem solved (hq:q.Prime) (size:q=3 ∨ 23≤q) (h:p∈covered q X) :
    IsLeast {M | SetPeriod (2*q*p) M} (value q p) ∧
      ∀M, SetPeriod (2*q*p) M → value q p∣M := by
  obtain ⟨hp,g⟩ := mem_filter.mp h
  obtain ⟨_,prime⟩ := Nat.mem_primesLE.mp hp
  rcases size with rfl|b
  · rw [Test,ite_eq_left rfl] at g
    exact Fair.least prime g.1 g.2.1 g.2.2
  rw [Test,ite_eq_right (by omega:q≠3)] at g
  rw [value,ite_eq_right (by omega:q≠3)]
  exact Ridge.Meld.least prime hq b g.1 g.2

theorem large_primes (big:23≤q) :
    ∀ᶠ X:ℕ in atTop,X.primeCounting≤64*q*(covered q X).card := by
  obtain ⟨N,pos,H⟩ := many
  filter_upwards [eventually_ge_atTop (q^N)] with X hx
  let b := Nat.log q X
  have up : q^b≤X := Nat.pow_log_le_self _ (by have : 0<q^N := (by positivity);omega)
  have last : X≤q*q^b := by
    rw [←pow_succ']
    exact (Nat.lt_pow_succ_log_self (by omega:1<q) _).le
  have B : N≤b := Nat.le_log_of_pow_le (by omega:1<q) hx
  have base : N≤q^b := B.trans (Nat.lt_pow_self (by omega:1<q)).le
  obtain ⟨d,e⟩ := Ridge.Meld.starts q b
  have bound := H X (q^b) (Ridge.Meld.start q b) 2 q (covered q X) base up last
    (by omega) (by decide) (by omega) (by
      intro p hp l u
      have g := Ridge.Meld.in_window big (pos.trans B) l u
      have z := Nat.mul_le_mul_right (q^b) (by omega:Ridge.Meld.start q b+2≤100)
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,?_⟩
      rw [Test,ite_eq_right (by omega:q≠3)]
      exact g)
  rw [mul_assoc 128] at bound
  rw [mul_assoc 64]
  omega

theorem positive_fraction (g:q=3 ∨ 23≤q) :
    ∀ᶠ X:ℕ in atTop,X.primeCounting≤factor q*(covered q X).card := by
  rcases g with rfl|b
  · exact three_primes
  unfold factor
  rw [ite_eq_right (by omega:q≠3)]
  exact large_primes b

theorem unbounded (hq:q.Prime) (g:q=3 ∨ 23≤q) (N:ℕ) :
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
end Torus.Duplex.Density.Meld
