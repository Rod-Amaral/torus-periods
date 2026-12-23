import TorusFiveArborOrbitRayCutValue
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem decompose (Q:q.Prime) (a:ℕ) (P:p.Prime) (C:q.Coprime p):
    exactFormula (q^a*p)=ordProj[q] (exactFormula (q^a*p))*
      ordProj[p] (exactFormula (q^a*p)):=by
  let L:=exactFormula (q^a*p)
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F:=(formula_period _ K).1.1
  apply Nat.dvd_antisymm
  · apply (Nat.factorization_le_iff_dvd F.1.ne'
      (Nat.mul_pos (Nat.ordProj_pos _ _) (Nat.ordProj_pos _ _)).ne').mp
    intro w
    by_cases D:w.Prime
    · by_cases W:w∣L
      · have Y:=supported_exact K w D W
        rcases two_primes Q P (Nat.mem_primeFactors.mpr ⟨D,Y,by omega⟩) with rfl|rfl
        · rw [mul_comm (ordProj[w] _),val_mul Q (C.symm.pow_left _) (Nat.ordProj_pos _ _)]
        rw [val_mul P (C.pow_left _) (Nat.ordProj_pos _ _)]
      rw [show (exactFormula (q^a*p)).factorization w=0 from Nat.factorization_eq_zero_of_not_dvd W]
      exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ D]
    exact Nat.zero_le _
  exact ((C.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)

theorem odd_decompose (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p):
    exactFormula (q*p)=ordProj[q] (exactFormula (q*p))*
      p^(if tau (q*p) (q^2*p^2)=2*(q*p) then 2 else 3 : ℕ):=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have R:=right_value Q Nat.one_pos P (O.trans gap) C
    (by rw [pow_one];exact sparse_prime Q gap)
    (show (exactFormula (q^1)).factorization q=2 by
      rw [pow_one,formula_odd_prime _ Q O,Nat.factorization_pow_self Q])
    (by rw [pow_one];nlinarith)
  rw [pow_one] at R
  have D:=decompose Q 1 P C
  rw [pow_one,R] at D
  exact D

theorem odd_at_square (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p)
    (B:tau (q*p) (q^2*p^2)=2*(q*p)):
    ∃k:ℕ,2≤k ∧ exactFormula (q*p)=q^k*p^2 ∧
      ∀j,tau (q*p) (q^j*p)=q*(p+1) ↔ k≤j:=by
  have S:=odd_decompose Q O P gap
  rw [ite_eq_left B] at S
  refine ⟨_,?_,S,fun j=>(odd_plane Q O P gap B).symm⟩
  by_contra! L
  have X:=(odd_plane Q O P gap B).mp (show (exactFormula (q*p)).factorization q≤1 by omega)
  rw [pow_one] at X
  exact (square_low Q O P gap).ne X

end Torus.ArcHeight
