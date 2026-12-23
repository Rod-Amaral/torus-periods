import TorusFiveArborOrbitRaySignalFront
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem enough (hm:1<m) (ht:0<T)
    (B:∀n,0<n → Supported m n → Boundary m n →
      ∀q∈m.primeFactors,n.factorization q<T.factorization q):
    SetPeriod m T:=by
  have H:=working_period hm
  have S:=supported_period m
  apply (pass_iff hm H S).mpr
  refine ⟨ht,?_⟩
  intro d U q F
  obtain ⟨n,D,Y,X⟩:=boundary_exists hm H S U
  obtain ⟨V,Z,_⟩:=(canonical hm H S).mp Y
  have L:=B n V Z X
  have W:=supported_mul Z F
  have Q:=(Nat.mem_primeFactors.mp F).1
  apply (Nat.mul_dvd_mul_right D q).trans
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos V Q.pos).ne' ht.ne').mp
  intro p
  by_cases P:p.Prime
  · by_cases C:p∣n*q
    · have R:=L p (Nat.mem_primeFactors.mpr ⟨P,W _ P C,by omega⟩)
      rw [Nat.factorization_mul V.ne' Q.ne_zero,add_apply]
      by_cases E:p=q
      · subst p
        rw [Q.factorization_self]
        exact R
      have A:¬p∣q:=fun J=>E ((Nat.prime_dvd_prime_iff_eq P Q).mp J)
      rw [Nat.factorization_eq_zero_of_not_dvd A,add_zero]
      exact R.le
    rw [Nat.factorization_eq_zero_of_not_dvd C]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ P]
  exact Nat.zero_le _

/-- Only boundary heights and their immediate neighbors need to be considered. -/
theorem boundary_cutoffs (hm:1<m) (ht:0<T) (A:Set ℕ)
    (W:∀n,0<n → Supported m n → Boundary m n →
      ∃h∈A,tau m n<h ∧ ∀q∈m.primeFactors,h≤tau m (n*q)):
    SetPeriod m T ↔ ∀h∈A,Cutoff.Period m h T:=by
  refine ⟨fun X _ _=>Cutoff.of_period ((setPeriod_iff hm).mp X) _,fun F=>enough hm ht ?_⟩
  intro n N S B q Y
  obtain ⟨h,J,G,E⟩:=W n N S B
  exact (F h J).cross hm N (Nat.mem_primeFactors.mp Y).1 G (E q Y)

end Torus.Indicator
