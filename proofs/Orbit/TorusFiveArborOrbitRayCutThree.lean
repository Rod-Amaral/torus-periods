import TorusFiveArborOrbitRayCutIndex
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem three_tests (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (E:(exactFormula (q^a)).factorization q=b):
    SetPeriod (q^a*p) T ↔ 0<T ∧
      tau (q^a*p) (ordProj[q] T*p)=q^a*(p+1) ∧
      tau (q^a*p) (ordProj[q] T*p^2)=2*(q^a*p) ∧
      tau (q^a*p) (q^b*ordProj[p] T)=2*(q^a*p):=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  rw [←and_assoc (a:=tau (q^a*p) (ordProj[q] T*p)=q^a*(p+1)),
    ←q_index Q A P V C,←p_index Q A P V C S E]
  constructor
  · intro H
    obtain ⟨Y,D⟩:=(period_iff_formula_dvd K).mp H
    have X:=(Nat.factorization_le_iff_dvd (formula_period _ K).1.1.1.ne' Y.ne').mpr D
    exact ⟨Y,X q,X p⟩
  rintro ⟨Y,J,U⟩
  apply from_parts K Y
  intro d G
  rcases two_primes Q P G with rfl|rfl
  · exact J
  exact U

theorem base_success (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (E:(exactFormula (q^a)).factorization q=b)
    (B:tau (q^a*p) (q^b*p^2)=2*(q^a*p)):
    SetPeriod (q^a*p) T ↔ 0<T ∧ q^b*p^2∣T ∧
      tau (q^a*p) (ordProj[q] T*p)=q^a*(p+1):=by
  rw [three_tests Q A P V C S E]
  constructor
  · rintro ⟨Y,W,X,Z⟩
    have J:=(power_full_iff Q A).mp (top_q Q A P C X)
    rw [E] at J
    have L:=top_p Q a P V C Z
    exact ⟨Y,((C.pow_left b).pow_right 2).mul_dvd_of_dvd_of_dvd
      ((Q.pow_dvd_iff_le_factorization Y.ne').mpr J)
      ((P.pow_dvd_iff_le_factorization Y.ne').mpr L),W⟩
  rintro ⟨Y,D,W⟩
  have X:=(Q.pow_dvd_iff_le_factorization Y.ne').mp ((dvd_mul_right ..).trans D)
  have Z:=(P.pow_dvd_iff_le_factorization Y.ne').mp ((dvd_mul_left ..).trans D)
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F:=Nat.mul_pos (Nat.pow_pos Q.pos (n:=b)) (Nat.pow_pos P.pos (n:=2))
  exact ⟨Y,W,le_antisymm (tau_bound ..) (B.ge.trans
    (mono_height K F (Nat.mul_dvd_mul_right (pow_dvd_pow _ X) _))),
    le_antisymm (tau_bound ..) (B.ge.trans
    (mono_height K F (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ Z))))⟩

end Torus.ArcHeight
