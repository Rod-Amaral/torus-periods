import TorusFiveArborOrbitRayCutLower
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem recover_top (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (E:(exactFormula (q^a)).factorization q=b)
    (W:q^a*(p+1)≤tau (q^a*p) (q^b*p) ∨
      (tau (q^a*p) (q^b*p^2)≠2*(q^a*p) ∧ p+1≤q^2))
    (H:Period (q^a*p) (2*(q^a*p)) T):SetPeriod (q^a*p) T:=by
  apply plane_only Q A P V C S H
  intro n N D Y
  rw [mul_comm (q^a) p]
  refine ⟨q,a,p,Q,A,P.pos,C.symm,rfl,?_⟩
  rcases W with L|⟨U,L⟩
  · have R:=top_floor Q A P.pos (show Period (p*q^a) (2*(p*q^a)) T by rwa [mul_comm p])
    have Z:=((power_full_iff Q A).mp R).trans D
    rw [E] at Z
    have X:p∣n:=by
      by_contra G
      rw [prime_projection P N,Nat.factorization_eq_zero_of_not_dvd G,pow_zero,one_column P.pos] at Y
      omega
    have F:q^b*p∣n:=(C.pow_left b).mul_dvd_of_dvd_of_dvd
      ((Q.pow_dvd_iff_le_factorization N.ne').mpr Z) X
    have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
    refine le_antisymm (projection Q P.pos N _) ?_
    rw [Y,mul_comm p]
    exact L.trans (mono_height K (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos) F)
  have Z:b<T.factorization q:=lt_of_not_ge (fun G=>U (top_trim Q A P V C H G))
  exact low_collision (k:=1) Q A P.pos C.symm N
    ((power_full_iff Q A).mpr E.le) (by rwa [Y]) (Z.trans_le D)

theorem one_level (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p) (L:2*q^a≤p ∨ p+1≤q^2):
    (∀T,SetPeriod (q^a*p) T ↔ Period (q^a*p) (2*(q^a*p)) T) ∨
    (∀T,SetPeriod (q^a*p) T ↔ Period (q^a*p) (q^a*(p+1)) T):=by
  let b:=(exactFormula (q^a)).factorization q
  by_cases W:q^a*(p+1)≤tau (q^a*p) (q^b*p) ∨
      (tau (q^a*p) (q^b*p^2)≠2*(q^a*p) ∧ p+1≤q^2)
  · left
    exact fun _=>⟨fun F=>((two_levels Q A P V C S).mp F).1,recover_top Q A P V C S rfl W⟩
  have B:tau (q^a*p) (q^b*p^2)=2*(q^a*p):=by
    rcases L with L|L
    · exact full_large Q P V C L ((power_full_iff Q A).mpr le_rfl)
    exact by_contradiction (fun U=>W (Or.inr ⟨U,L⟩))
  right
  exact fun _=>⟨fun F=>((two_levels Q A P V C S).mp F).2,
    recover_low Q A P V C S rfl B (lt_of_not_ge (fun X=>W (Or.inl X)))⟩

end Torus.ArcHeight
