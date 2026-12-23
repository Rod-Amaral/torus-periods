import TorusFiveArborOrbitRayCutUpper
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem power_level (Q:q.Prime) (A:0<a):
    SetPeriod (q^a) T ↔ Period (q^a) (2*q^a) T:=by
  have K:=Nat.one_lt_pow A.ne' Q.one_lt
  refine ⟨fun F=>of_period ((setPeriod_iff K).mp F) _,fun H=>?_⟩
  apply from_parts K H.1
  intro p F
  have Y:=(Nat.mem_primeFactors.mp F)
  have D:=(Nat.prime_dvd_prime_iff_eq Y.1 Q).mp (Y.1.dvd_of_dvd_pow Y.2.1)
  subst p
  apply (power_full_iff Q A).mp
  rw [←primary Q a H.1]
  exact top_value K H

theorem powers_far (Q:q.Prime) (A:0<a) (P:p.Prime) (big:2*q^a<p):
    (∀T,SetPeriod (q^a*p) T ↔ Period (q^a*p) (2*(q^a*p)) T) ∨
    (∀T,SetPeriod (q^a*p) T ↔ Period (q^a*p) (q^a*(p+1)) T):=by
  have G:=Nat.le_self_pow A.ne' q
  have :=Q.two_le
  have C:=(Nat.coprime_primes Q P).mpr (by omega)
  exact one_level Q A P (by omega) C (sparse_large big.le) (Or.inl big.le)

theorem semiprime (Q:q.Prime) (P:p.Prime) (gap:q≤p):
    (∀T,SetPeriod (q*p) T ↔ Period (q*p) (2*(q*p)) T) ∨
    (∀T,SetPeriod (q*p) T ↔ Period (q*p) (q*(p+1)) T):=by
  rcases gap.eq_or_lt with E|E
  · subst p
    left
    intro T
    rw [←sq]
    exact power_level Q (by decide)
  have V:=Q.two_le
  have C:=(Nat.coprime_primes Q P).mpr E.ne
  have L:2*q^1≤p ∨ p+1≤q^2:=by
    rw [pow_one]
    rcases le_or_gt (2*q) p with B|B
    · exact Or.inl B
    right
    nlinarith
  simpa only [pow_one] using one_level Q Nat.one_pos P (by omega) C
    (by rw [pow_one];exact sparse_prime Q E) L

end Torus.ArcHeight
