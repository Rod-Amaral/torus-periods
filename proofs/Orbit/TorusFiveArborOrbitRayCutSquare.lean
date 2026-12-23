import TorusFiveArborOrbitRayCutSemiprime
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


/-- For odd q the double-plane estimate is already strict at the first square. -/
theorem square_low (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p):
    tau (q*p) (q*p)<q*(p+1):=by
  have H:=OrbitRay.square_prime Q O P gap.ne
  by_contra! L
  have X:=(Nat.mul_le_mul_left (q*q+(q-1)) L).trans H
  have U:q^2<(q-1)*(p+1):=by
    have :=Nat.mul_le_mul_left (q-1) (show q+2≤p+1 by omega)
    rw [show (q-1)*(q+2)=q^2+q-2 by
      have :=Nat.succ_pred_eq_of_pos Q.pos
      rw [Nat.pred_eq_sub_one] at this
      nlinarith] at this
    omega
  have W:=Nat.mul_lt_mul_of_pos_left U Q.pos
  nlinarith only [X,W]

theorem square_up (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p):
    q*(p+1)≤tau (q*p) (q*p^2):=by
  let _ : Fact p.Prime:=⟨P⟩
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have X:tau (p^1) (p^2)=2*p^1:=by rw [pow_one,full_square P (O.trans gap)]
  have J:=Transfer.product q q 1 2 0 (by decide)
    Q.pos Q.pos (C.mul_left C)
    (by rw [plane _ Q O,pow_one];omega) X
  rw [pow_one,plane _ Q O] at J
  rw [show tau (q*p) (q*p^2)=p*(q+1) from J]
  nlinarith

theorem plane_powers (Q:q.Prime) (O:2<q) (P:p.Prime) (gap:q<p)
    (H:Period (q*p) (q*(p+1)) T):
    q^2*p^2∣T:=by
  have C:=(Nat.coprime_primes Q P).mpr gap.ne
  have W:=square_low Q O P gap
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ Q.pos)
  have D:=H.cross K (Nat.mul_pos Q.pos P.pos) P W
    (by rw [mul_assoc,←sq];exact square_up Q O P gap)
  have J:=P.factorization_pos_of_dvd (Nat.mul_pos Q.pos P.pos).ne' (dvd_mul_left ..)
  apply ((C.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
  · apply (Q.pow_dvd_iff_le_factorization H.1.ne').mpr
    by_contra! L
    have X:=plane_trim Q Nat.one_pos P (O.trans gap) C (by rwa [pow_one])
      (show T.factorization q≤1 by omega)
    rw [pow_one] at X
    exact W.ne X
  exact (P.pow_dvd_iff_le_factorization H.1.ne').mpr (by omega)

end Torus.ArcHeight
