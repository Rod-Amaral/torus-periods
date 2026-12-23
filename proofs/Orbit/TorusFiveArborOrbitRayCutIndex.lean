import TorusFiveArborOrbitRayCutResolve
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem val_away (Q:q.Prime) (P:p.Prime) (C:p≠q)
    (R:0<r) (k:ℕ):(r*q^k).factorization p=r.factorization p:=by
  rw [Nat.factorization_mul R.ne' (Nat.pow_pos Q.pos).ne',add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬p∣q^k from fun D=>
      C ((Nat.prime_dvd_prime_iff_eq P Q).mp (P.dvd_of_dvd_pow D))),add_zero]

theorem resolved_iff (hm:1<m) (F:q∈m.primeFactors):
    (exactFormula m).factorization q≤k ↔
      ∀n,0<n → k≤n.factorization q → Saturated m n:=by
  have K:=(formula_period _ hm).1.1
  refine ⟨fun D _ N G=>saturated_of_large hm K N F (D.trans G),fun B=>?_⟩
  let r:=ordCompl[q] (exactFormula m)
  have Q:=(Nat.mem_primeFactors.mp F).1
  have R:0<r:=Nat.ordCompl_pos _ K.1.ne'
  have Y:r*ordProj[q] (exactFormula m)=exactFormula m:=Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
  have U:=val_mul Q (Nat.coprime_ordCompl Q K.1.ne').symm R k
  have Z:=Nat.mul_pos R (Nat.pow_pos Q.pos (n:=k))
  have J:SetPeriod m (r*q^k):=by
    apply enough hm Z
    intro n N _ X p W
    by_cases D:p=q
    · subst p
      rw [U]
      exact lt_of_not_ge (fun G=>X.1 (B _ N G))
    have P:=(Nat.mem_primeFactors.mp W).1
    have H:=val_away Q P D R ((exactFormula m).factorization q)
    rw [Y] at H
    rw [val_away Q P D R,←H]
    exact lt_of_not_ge (fun G=>X.1 (saturated_of_large hm K N W G))
  have M:=((Nat.factorization_le_iff_dvd K.1.ne' Z.ne').mpr
    ((period_iff_formula_dvd hm).mp J).2) q
  exact M.trans_eq U

theorem q_index (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p):
    (exactFormula (q^a*p)).factorization q≤k ↔
      tau (q^a*p) (q^k*p)=q^a*(p+1) ∧ tau (q^a*p) (q^k*p^2)=2*(q^a*p):=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F:=(formula_period _ K).1.1
  refine ⟨fun D=>⟨plane_trim Q A P V C (of_period F _) D,
    top_trim Q A P V C (of_period F _) D⟩,?_⟩
  rintro ⟨W,Y⟩
  apply (resolved_iff K (Nat.mem_primeFactors.mpr
    ⟨Q,dvd_mul_of_dvd_left (dvd_pow_self _ A.ne') _,by omega⟩)).mpr
  exact fun _=>left_resolved Q A P V C W Y

theorem p_index (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (E:(exactFormula (q^a)).factorization q=b):
    (exactFormula (q^a*p)).factorization p≤j ↔
      tau (q^a*p) (q^b*p^j)=2*(q^a*p):=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F:=(formula_period _ K).1.1
  refine ⟨old_trim Q A P C E (of_period F _),fun Y=>?_⟩
  apply (resolved_iff K (Nat.mem_primeFactors.mpr ⟨P,dvd_mul_left ..,by omega⟩)).mpr
  exact fun _=>right_resolved Q A P V C S E Y

end Torus.ArcHeight
