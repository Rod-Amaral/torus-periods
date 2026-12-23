import TorusFiveArborOrbitRayBandUpper
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem EdgeData.cross_prime (E:EdgeData q p a b) {h:ℕ}
    (lo:2*q*q^b≤h) (hi:h≤4*q*p) (R:Cutoff.Period (2*q*p) h r):p^2∣r:=by
  have P:=E.prime
  have L:=R.cross E.size E.positive P (E.below.trans_le lo) (by rwa [E.top])
  have D:p∣saddle q p a b:=dvd_mul_left ..
  have Z:=P.factorization_pos_of_dvd E.positive.ne' D
  exact (P.pow_dvd_iff_le_factorization R.1.ne').mpr (by omega)

theorem EdgeData.upper_exact (E:EdgeData q p a b):
    IsLeast {r|Cutoff.Period (2*q*p) (2*q*(p+1)) r} (p^2*upperLevel q p b) ∧
    ∀r,Cutoff.Period (2*q*p) (2*q*(p+1)) r ↔ 0<r ∧ p^2*upperLevel q p b∣r:=by
  have P:=E.prime
  have :=E.big
  have :=E.large
  have A:=upper_pass E.qprime E.big P E.large E.hi E.high
  have K (r:ℕ) (H:Cutoff.Period (2*q*p) (2*q*(p+1)) r):p^2*upperLevel q p b∣r:=by
    obtain ⟨s,rfl⟩:=E.cross_prime (Nat.mul_le_mul_left _ E.hi.le)
      (by have :=Nat.mul_le_mul_left (2*q) (show p+1≤2*p by omega)
          rw [show 4*q*p=2*q*(2*p) by ring];exact this) H
    exact Nat.mul_dvd_mul_left _
      ((sample_eq E.qprime E.big P E.large E.hi E.high).mp (Cutoff.of_global P H)).2
  refine ⟨⟨A,fun r h=>Nat.le_of_dvd h.1 (K _ h)⟩,fun r=>⟨fun h=>⟨h.1,K _ h⟩,?_⟩⟩
  rintro ⟨hr,s,rfl⟩
  exact ⟨hr,fun n hn=>A.shift hn s⟩


end Torus.Duplex.Ridge.Palette
