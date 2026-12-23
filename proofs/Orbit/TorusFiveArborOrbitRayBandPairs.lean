import TorusFiveArborOrbitRayBandRecur
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


open Duplex Duplex.Ridge Digits Ovals

theorem pair_top (P:p.Prime) (big:17≤p):
    tau (2*p) (2^a*p) = 2*(p+1) ↔ Nat.clog 2 (p+1)≤a := by
  have g := Linear.sharp Nat.prime_two Nat.one_pos P (Or.inl ⟨rfl,big⟩) a
  rw [formula_binary 1 Nat.one_pos,Nat.factorization_pow_self Nat.prime_two,pow_one] at g
  have := Nat.clog_pos (by decide:1<2) (show 1<p+1 by omega)
  omega

theorem pair_level (P:p.Prime) (big:17≤p):
    IsLeast {r|Period (2*p) (2*(p+1)) r} (2^(Nat.clog 2 (p+1))*p^2) ∧
    ∀r,Period (2*p) (2*(p+1)) r ↔ 0<r ∧ 2^(Nat.clog 2 (p+1))*p^2∣r:=by
  let a:=Nat.clog 2 (p+1)-1
  have H:SetPeriod (2*p) (2^(Nat.clog 2 (p+1))*p^2):=by
    rw [twice_prime_iff P,twicePeriod,ite_eq_right (by omega:p≠3),
      ite_eq_right (by omega:¬p≤5),ite_eq_right (by omega:¬p≤7),
      ite_eq_right (by omega:¬p≤13)]
    exact ⟨by positivity,dvd_rfl⟩
  have V:1<Nat.clog 2 (p+1):=by
    by_contra! h
    have :=(Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp h
    rw [pow_one] at this
    omega
  have K:a+1=Nat.clog 2 (p+1):=by unfold a;omega
  have D:2^(Nat.clog 2 (p+1))*p^2=2^a*p*(2*p):=by rw [←K];ring
  have G:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have S:Squarefree (2*p):=(Nat.squarefree_mul G).mpr
    ⟨(Nat.squarefree_and_prime_pow_iff_prime.mpr Nat.prime_two).1,
      (Nat.squarefree_and_prime_pow_iff_prime.mpr P).1⟩
  rw [D] at H ⊢
  suffices exactFormula (2*p)=2^a*p*(2*p) ∧
      IsLeast {r|Period (2*p) (2*(p+1)) r} (2^a*p*(2*p)) ∧
      ∀r,Period (2*p) (2*(p+1)) r ↔ 0<r ∧ 2^a*p*(2*p)∣r from this.2
  apply single_corner (by omega) (by positivity) S H
  · have L:=primeBound Nat.prime_two P (by omega) (n:=a)
    by_contra! M
    have :=(pair_top P big).mp (le_antisymm L M)
    omega
  · rw [factors P]
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with e|e<;>subst i
    · rw [show 2^a*p*2=2^(a+1)*p by ring]
      exact ((pair_top P big).mpr K.ge).ge
    have U:tau 2 (2^a)=4:=by
      have B:=power_full_iff (b:=a) Nat.prime_two (by decide:0<1)
      rw [formula_binary 1 (by decide),Nat.factorization_pow_self Nat.prime_two] at B
      exact B.mpr (by omega)
    rw [show 2^a*p*p=p^2*2^a by ring,above_square (by decide) P (by omega) (by positivity),U]
    omega
  intro i hi
  obtain ⟨I,X,_⟩:=Nat.mem_primeFactors.mp hi
  refine Nat.mem_primeFactors.mpr ⟨I,?_,by omega⟩
  rcases I.dvd_mul.mp X with Z|Z
  · exact dvd_mul_of_dvd_left (I.dvd_of_dvd_pow Z) _
  exact dvd_mul_of_dvd_right Z _

end Torus.Cutoff
