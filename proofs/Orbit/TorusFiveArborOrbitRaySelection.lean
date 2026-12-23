import TorusFiveArborOrbitRayWitness
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


theorem finite_witness (hm:1<m) (H:q∈(exactFormula m).primeFactors):
    ∃n:ℕ,0<n ∧ n*q∣exactFormula m ∧ tau m n<tau m (n*q) ∧
      (exactFormula m).factorization q=n.factorization q+1:=by
  obtain ⟨n,hn,Y,E⟩:=witness hm H
  obtain ⟨Q,T,U⟩:=Nat.mem_primeFactors.mp H
  have K:=(formula_period _ hm).1.1
  let k:=exactFormula m
  have g:=Nat.gcd_pos_of_pos_left k hn
  have X:=Nat.mul_pos hn Q.pos
  have V:n.gcd k*q∣k:=by
    apply (Nat.factorization_le_iff_dvd (Nat.mul_pos g Q.pos).ne' U).mp
    intro i
    rw [Nat.factorization_mul g.ne' Q.ne_zero,add_apply,
      Nat.factorization_gcd hn.ne' U,Finsupp.inf_apply]
    by_cases D:i=q
    · subst i;rw [Q.factorization_self]
      omega
    have I:q.factorization i=0:=by
      by_cases W:i.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun v=>D ((Nat.prime_dvd_prime_iff_eq W Q).mp v))
      exact Nat.factorization_eq_zero_of_not_prime _ W
    rw [I,add_zero]
    exact inf_le_right
  have Z: (n*q).gcd k∣n.gcd k*q:=by
    rw [←Nat.gcd_mul_right]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right ..)
  refine ⟨_,g,V,?_,?_⟩
  · rw [K.reduce hm hn,K.reduce hm X] at Y
    exact Y.trans_le (mono_height hm (Nat.gcd_pos_of_pos_left _ X) Z)
  rw [Nat.factorization_gcd hn.ne' U,Finsupp.inf_apply]
  omega

theorem level_selection (hm:1<m):
    ∃s:ℕ→ℕ,∀r:ℕ,0<r → (SetPeriod m r ↔
      ∀q∈(exactFormula m).primeFactors,Period m (s q) r):=by
  classical
  choose! f F using fun q h=>finite_witness hm (q:=q) h
  refine ⟨fun q=>tau m (f q*q),fun r hr=>⟨fun H _ _=>of_period ((setPeriod_iff hm).mp H) _,?_⟩⟩
  intro V
  apply (period_iff_formula_dvd hm).mpr
  refine ⟨hr,(Nat.factorization_le_iff_dvd (formula_period _ hm).1.1.1.ne' hr.ne').mp ?_⟩
  intro q
  by_cases Q:q.Prime
  · by_cases T:q∣exactFormula m
    · have X:=Nat.mem_primeFactors.mpr ⟨Q,T,(formula_period _ hm).1.1.1.ne'⟩
      obtain ⟨hn,_,Y,E⟩:=F q X
      rw [E]
      exact (V q X).cross hm hn Q Y le_rfl
    rw [Nat.factorization_eq_zero_of_not_dvd T]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ Q]
  exact Nat.zero_le _

end Torus.Cutoff
