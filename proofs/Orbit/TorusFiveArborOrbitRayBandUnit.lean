import TorusFiveArborOrbitRayBandCarry
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Digits Ovals Extension
variable {S T s u v e w:ℕ}


theorem primary_floor (H:q∈m.primeFactors)
    (F:Period m (2*ordProj[q] m) T):component m q≤T.factorization q:=by
  obtain ⟨Q,V,G⟩:=Nat.mem_primeFactors.mp H
  have R:=Nat.ordCompl_pos q G
  have A:=Q.factorization_pos_of_dvd G V
  have C:=(Nat.coprime_ordCompl Q G).symm
  have Y:ordCompl[q] m * ordProj[q] m=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have D:Period (ordCompl[q] m*ordProj[q] m) (ordProj[q] m*tau (ordCompl[q] m) 1) T:=by
    rw [Y,one_column R,mul_comm _ 2];exact F
  have Z:=restore_one Q A R C Nat.one_pos (by rwa [mul_one]) D le_rfl
  have B:=Nat.ordProj_pos m q
  have U:=Nat.ordProj_pos T q
  have W:=(C.symm.pow_left (T.factorization q)).mul_left (C.symm.pow_left (m.factorization q))
  rw [one_mul,one_column R,mul_comm (ordCompl[q] m),transpose_tau (Nat.mul_pos B R) U,
    strip _ _ _ U B R W,transpose_tau U B,mul_comm _ 2] at Z
  exact (power_full_iff Q A).mp Z

theorem from_parts (hm:1<m) (ht:0<T)
    (D:∀q∈m.primeFactors,(exactFormula m).factorization q≤T.factorization q):
    SetPeriod m T:=by
  apply (period_iff_formula_dvd hm).mpr
  refine ⟨ht,(Nat.factorization_le_iff_dvd (formula_period _ hm).1.1.1.ne' ht.ne').mp ?_⟩
  intro q
  by_cases Q:q.Prime
  · by_cases V:q∣m
    · exact D q (Nat.mem_primeFactors.mpr ⟨Q,V,by omega⟩)
    have X:¬q∣exactFormula m:=by
      intro Z
      have B:=(formula_period _ hm).2 (period m) ⟨period_pos _,fun n hn=>periodic _ n hm hn⟩
      exact V (prime_of_period Q (Z.trans B))
    rw [Nat.factorization_eq_zero_of_not_dvd X]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ Q]
  exact Nat.zero_le _

theorem part_pass (hm:1<m) (H:q∈m.primeFactors)
    (D:component m q+k≤T.factorization q)
    (W:∀u:ℕ,q^(k+1)<u → u≤2*ordCompl[q] m → Period m (ordProj[q] m*u) T):
    (exactFormula m).factorization q≤T.factorization q:=by
  let j:=T.factorization q-component m q
  have Q:=(Nat.mem_primeFactors.mp H).1
  have U:component m q+j=T.factorization q:=by unfold j;omega
  rw [←U]
  apply arithmetic_part (T:=T) hm H U.ge
  exact fun u L=>W _ ((Nat.pow_le_pow_right Q.pos (by unfold j;omega:k+1≤j+1)).trans_lt L)

end Torus.Cutoff
