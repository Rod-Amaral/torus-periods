import TorusFiveArborOrbitRayCutHeights
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem right_resolved (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (E:(exactFormula (q^a)).factorization q=b)
    (F:tau (q^a*p) (q^b*p^j)=2*(q^a*p))
    (N:0<n) (G:j≤n.factorization p):Saturated (q^a*p) n:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  refine ⟨p,1,q^a,P,Nat.one_pos,Nat.pow_pos Q.pos,C.pow_left _,by rw [pow_one],?_⟩
  rcases S n N with Y|Y
  · have Z:=low_collision (k:=0) P Nat.one_pos (Nat.pow_pos Q.pos (n:=a))
      (C.pow_left _) N (b:=2) (by rw [pow_one,full_square P V])
      (by rw [pow_one];exact Y) ((top_p Q a P V C F).trans G)
    rw [pow_one] at Z ⊢
    exact Z
  have D:=(power_full_at Q A N).mp Y
  rw [E] at D
  have M:=((C.pow_left b).pow_right j).mul_dvd_of_dvd_of_dvd D
    ((P.pow_dvd_iff_le_factorization N.ne').mpr G)
  rw [pow_one,Y,show p*(2*q^a)=2*(q^a*p) by ring]
  exact le_antisymm (tau_bound ..) (F.ge.trans
    (mono_height K (Nat.mul_pos (Nat.pow_pos Q.pos) (Nat.pow_pos P.pos)) M))

theorem left_resolved (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (W:tau (q^a*p) (q^k*p)=q^a*(p+1))
    (F:tau (q^a*p) (q^k*p^2)=2*(q^a*p))
    (N:0<n) (G:k≤n.factorization q):Saturated (q^a*p) n:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have D:=(Q.pow_dvd_iff_le_factorization N.ne').mpr G
  have X:tau (q^a*p) n≤q^a*tau p n:=by rw [mul_comm (q^a) p];exact projection Q P.pos N _
  refine ⟨q,a,p,Q,A,P.pos,C.symm,mul_comm ..,le_antisymm X ?_⟩
  rcases plane_cases P V N with Y|Y|Y
  · rw [mul_comm (q^a) p]
    exact (low_collision (k:=0) Q A P.pos C.symm N
      (top_q Q A P C F) (by rw [pow_one,Y];exact Q.two_le) G).ge
  · have Z:p∣n:=by
      by_contra J
      rw [prime_projection P N,Nat.factorization_eq_zero_of_not_dvd J,pow_zero,one_column P.pos] at Y
      omega
    rw [Y,←W]
    exact mono_height K (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos)
      ((C.pow_left k).mul_dvd_of_dvd_of_dvd D Z)
  rw [Y,show q^a*(2*p)=2*(q^a*p) by ring,←F]
  exact mono_height K (Nat.mul_pos (Nat.pow_pos Q.pos) (Nat.pow_pos P.pos))
    (((C.pow_left k).pow_right 2).mul_dvd_of_dvd_of_dvd D ((prime_full_at P V N).mp Y))

end Torus.ArcHeight
