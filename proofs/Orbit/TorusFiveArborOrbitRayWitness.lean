import TorusFiveArborOrbitRayCorner
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


theorem full_iff (hm:1<m) (hr:0<r):
    SetPeriod m r ↔ ∀n q,0<n → q.Prime → tau m n<tau m (n*q) →
      n.factorization q<r.factorization q:=by
  constructor
  · intro H n q hn Q E
    exact (of_period ((setPeriod_iff hm).mp H) _).cross hm hn Q E le_rfl
  intro H
  have B (h:ℕ):Period m h r:=(period_iff_edges hm hr).mpr
    (fun n q e=>H n q e.1 e.2.1 (lt_of_lt_of_le e.2.2.1 e.2.2.2))
  refine (setPeriod_iff hm).mpr ⟨hr,fun n hn=>?_⟩
  exact le_antisymm (((B _).2 n hn).mp le_rfl) (((B _).2 n hn).mpr le_rfl)

/-- Every primary exponent needed for the full period has a witness. -/
theorem witness (hm:1<m) (H:q∈(exactFormula m).primeFactors):
    ∃n:ℕ,0<n ∧ tau m n<tau m (n*q) ∧ (exactFormula m).factorization q=n.factorization q+1:=by
  let k:=exactFormula m
  obtain ⟨Q,T,U⟩:=Nat.mem_primeFactors.mp H
  have K:0<k:=(formula_period _ hm).1.1.1
  have J:0<k/q:=Nat.div_pos (Nat.le_of_dvd K T) Q.pos
  have E:¬SetPeriod m (k/q):=fun R=>(Nat.div_lt_self K Q.one_lt).not_ge
    (Nat.le_of_dvd J ((period_iff_formula_dvd hm).mp R).2)
  rw [full_iff hm J] at E
  push Not at E
  obtain ⟨n,i,hn,I,R,L⟩:=E
  have V:= (full_iff hm K).mp ((period_iff_formula_dvd hm).mpr ⟨K,dvd_rfl⟩) n i hn I R
  rw [Nat.factorization_div T,Finsupp.tsub_apply] at L
  by_cases W:i=q
  · subst i
    rw [Q.factorization_self] at L
    exact ⟨n,hn,R,by unfold k at V;omega⟩
  have Y:q.factorization i=0:=Nat.factorization_eq_zero_of_not_dvd
    (fun v=>W ((Nat.prime_dvd_prime_iff_eq I Q).mp v))
  rw [Y] at L
  unfold k at V
  omega

end Torus.Cutoff
