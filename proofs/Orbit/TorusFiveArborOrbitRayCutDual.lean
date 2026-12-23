import TorusFiveArborOrbitRayCutPlanes
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem plane_only (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (H:Period (q^a*p) (2*(q^a*p)) T)
    (F:∀n,0<n → T.factorization q≤n.factorization q → tau p n=p+1 →
      Saturated (q^a*p) n):
    SetPeriod (q^a*p) T:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  apply enough K H.1
  intro n N _ B d G
  rcases two_primes Q P G with rfl|rfl
  · have U:¬Saturated (p*d^a) n:=by rw [mul_comm];exact B.1
    have X:=top_two Q A P.pos C.symm N
      (show Period (p*d^a) (2*(p*d^a)) T by rwa [mul_comm p]) (F:=U)
    rcases plane_cases P V N with Y|Y|Y
    · exact X (Or.inl (Y.le.trans Q.two_le))
    · exact lt_of_not_ge (fun D=>B.1 (F _ N D Y))
    exact X (Or.inr Y)
  apply top_two P (by decide:0<1) (Nat.pow_pos Q.pos (n:=a)) (C.pow_left _) N
    (by rwa [pow_one]) (S n N)
  rw [pow_one];exact B.1

theorem two_levels (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p):
    SetPeriod (q^a*p) T ↔
      Period (q^a*p) (2*(q^a*p)) T ∧ Period (q^a*p) (q^a*(p+1)) T:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  refine ⟨fun H=>⟨of_period ((setPeriod_iff K).mp H) _,of_period ((setPeriod_iff K).mp H) _⟩,?_⟩
  rintro ⟨H,Y⟩
  apply plane_only Q A P V C S H
  intro n N D F
  rw [mul_comm (q^a) p]
  exact ⟨q,a,p,Q,A,P.pos,C.symm,rfl,restore_all Q A P.pos C.symm N
    (by rwa [F,mul_comm p]) D⟩

end Torus.ArcHeight
