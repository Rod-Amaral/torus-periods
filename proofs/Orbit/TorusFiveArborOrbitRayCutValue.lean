import TorusFiveArborOrbitRayCutThree
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem right_value (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (E:(exactFormula (q^a)).factorization q=b)
    (Y:2*q^a≤p^2):
    (exactFormula (q^a*p)).factorization p=
      if tau (q^a*p) (q^b*p^2)=2*(q^a*p) then 2 else 3:=by
  let _ : Fact p.Prime:=⟨P⟩
  have L:=top_p Q a P V C ((p_index Q A P V C S E).mp le_rfl)
  have X:tau (p^1) (p^2)=2*p^1:=by rw [pow_one,full_square P V]
  have B:=(power_full_iff Q A).mpr E.le
  have H:=Transfer.product (q^a) (q^b) 1 2 1 (by decide)
    (Nat.pow_pos Q.pos) (Nat.pow_pos Q.pos) ((C.pow_left _).mul_left (C.pow_left _))
    (by rw [B];exact Y) X
  rw [pow_one,B,show p*(2*q^a)=2*(q^a*p) by ring] at H
  have U:=(p_index Q A P V C S E).mpr H
  split_ifs with F
  · exact le_antisymm ((p_index Q A P V C S E).mpr F) L
  have G:=mt (p_index Q A P V C S E).mp F
  omega

theorem q_far (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (E:(exactFormula (q^a)).factorization q=b)
    (B:tau (q^a*p) (q^b*p^2)=2*(q^a*p)):
    (exactFormula (q^a*p)).factorization q≤k ↔ b≤k ∧
      tau (q^a*p) (q^k*p)=q^a*(p+1):=by
  rw [q_index Q A P V C]
  constructor
  · rintro ⟨W,X⟩
    exact ⟨E.ge.trans ((power_full_iff Q A).mp (top_q Q A P C X)),W⟩
  rintro ⟨U,W⟩
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F:=Nat.mul_pos (Nat.pow_pos Q.pos (n:=b)) (Nat.pow_pos P.pos (n:=2))
  exact ⟨W,le_antisymm (tau_bound ..) (B.ge.trans
    (mono_height K F (Nat.mul_dvd_mul_right (pow_dvd_pow _ U) _)))⟩

theorem odd_plane (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p)
    (B:tau (q*p) (q^2*p^2)=2*(q*p)):
    (exactFormula (q*p)).factorization q≤k ↔ tau (q*p) (q^k*p)=q*(p+1):=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have X:=q_far (k:=k) Q Nat.one_pos P (O.trans gap) C
    (show (exactFormula (q^1)).factorization q=2 by
      rw [pow_one,formula_odd_prime _ Q O,Nat.factorization_pow_self Q])
    (by rwa [pow_one])
  rw [pow_one] at X
  rw [X]
  refine ⟨And.right,fun F=>⟨?_,F⟩⟩
  by_contra! L
  have D:q^k∣q:=by simpa only [pow_one] using pow_dvd_pow q (show k≤1 by omega)
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ Q.pos)
  exact (square_low Q O P gap).not_ge (F.ge.trans
    (mono_height K (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos) (Nat.mul_dvd_mul_right D p)))

end Torus.ArcHeight
