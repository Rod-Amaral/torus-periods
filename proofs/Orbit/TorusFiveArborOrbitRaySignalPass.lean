import TorusFiveArborOrbitRaySignalMissing
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


/-- Exclude heights at which a primary projection is sharp. -/
noncomputable def exceptions (m u:ℕ):Finset ℕ:=by
  classical
  exact u.divisors.filter fun n=>¬Saturated m n

theorem mem_exceptions:n∈exceptions m u ↔ n∣u ∧ u≠0 ∧ ¬Saturated m n:=by
  classical
  simp only [exceptions,mem_filter,Nat.mem_divisors,and_assoc]

def Supported (m u:ℕ):Prop:=∀q:ℕ,q.Prime→q∣u→q∣m

def Pass (m u T:ℕ):Prop:= ∀d∈exceptions m u,∀q∈m.primeFactors,d*q∣T

theorem pass (hm:1<m) (H:IsPeriod m T) (S:Supported m u):Pass m u T:=by
  intro d U q F
  obtain ⟨Q,_,V⟩:=Nat.mem_primeFactors.mp F
  obtain ⟨D,N,B⟩:=mem_exceptions.mp U
  have J:=Nat.pos_of_dvd_of_pos D (Nat.pos_of_ne_zero N)
  have L (p:ℕ) (X:p∈m.primeFactors):d.factorization p<T.factorization p:=
    lt_of_not_ge (fun W=>B (saturated_of_large hm H J X W))
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos J Q.pos).ne' H.1.ne').mp
  rw [Nat.factorization_mul J.ne' Q.ne_zero]
  intro p
  rw [add_apply]
  by_cases E:p=q
  · subst p
    rw [Q.factorization_self]
    exact L q F
  by_cases P:p.Prime
  · have Z:¬p∣q:=fun A=>E ((Nat.prime_dvd_prime_iff_eq P Q).mp A)
    rw [Nat.factorization_eq_zero_of_not_dvd Z,add_zero]
    by_cases C:p∣d
    · exact (L p (Nat.mem_primeFactors.mpr ⟨P,S p P (C.trans D),V⟩)).le
    rw [Nat.factorization_eq_zero_of_not_dvd C]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ P,Nat.factorization_eq_zero_of_not_prime q P]
  exact Nat.zero_le _

end Torus.Indicator
