import TorusFiveArborOrbitRayBandIff
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


theorem exact_edge (hm:1<m) (H:SetPeriod m k)
    (F:∀q∈k.primeFactors,∃n,Edge m h n q ∧ k.factorization q≤n.factorization q+1):
    exactFormula m=k ∧ IsLeast {r|Period m h r} k ∧
      ∀r,Period m h r ↔ 0<r ∧ k∣r:=by
  have K:=(setPeriod_iff hm).mp H
  have D (r:ℕ) (B:Period m h r):k∣r:=by
    apply (Nat.factorization_le_iff_dvd K.1.ne' B.1.ne').mp
    intro q
    by_cases Q:q.Prime
    · by_cases T:q∣k
      · obtain ⟨n,E,Y⟩:=F q (Nat.mem_primeFactors.mpr ⟨Q,T,K.1.ne'⟩)
        have :=(period_iff_edges hm B.1).mp B n q E
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd T]
      exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ Q]
    exact Nat.zero_le _
  have Y:exactFormula m=k:=Nat.dvd_antisymm ((period_iff_formula_dvd hm).mp H).2
    (D _ (of_period (formula_period m hm).1.1 h))
  refine ⟨Y,⟨of_period K h,fun r B=>Nat.le_of_dvd B.1 (D _ B)⟩,
    fun r=>⟨fun B=>⟨B.1,D _ B⟩,fun B=>?_⟩⟩
  rw [←Y,←period_iff_formula_dvd hm] at B
  exact of_period ((setPeriod_iff hm).mp B) h

theorem single_corner (hm:1<m) (hn:0<n) (sq:Squarefree m)
    (H:SetPeriod m (n*m)) (low:tau m n<h)
    (high:∀q∈m.primeFactors,h≤tau m (n*q))
    (cover:∀q∈n.primeFactors,q∈m.primeFactors):
    exactFormula m=n*m ∧ IsLeast {r|Period m h r} (n*m) ∧
      ∀r,Period m h r ↔ 0<r ∧ n*m∣r:=by
  apply exact_edge hm H
  rw [Nat.primeFactors_mul hn.ne' (by omega:0<m).ne']
  intro q hq
  have V:q∈m.primeFactors:= (mem_union.mp hq).elim (cover q) id
  obtain ⟨Q,U,R⟩:=Nat.mem_primeFactors.mp V
  refine ⟨n,⟨hn,Q,low,high _ V⟩,?_⟩
  rw [Nat.factorization_mul hn.ne' R,add_apply,
    Nat.factorization_eq_one_of_squarefree sq Q U]

end Torus.Cutoff
