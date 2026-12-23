import TorusFiveArborOrbitRayCastleOne
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


theorem enough (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (qr:(r*p*h).Coprime q) (pr:(r*h).Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1))
    (low:r*(p+1)≤q^(k+1)+d+1)
    (N:0<h) (F:Compels r p d h)
    (cnt:u+v=p+1) (lab:Labels r h (u+v*q^a)) (budget:u*r+v≤q^(k+1)):
    (exactFormula (r*q^a*p)).factorization q≤target q a k:=by
  have :=Nat.mul_pos R (Nat.pow_pos Q.pos (n:=a))
  have J:=Mix.plane_mix P (by omega) R N A Q qr pr cnt lab budget
    ((power_full_iff Q A).mpr le_rfl)
  apply reaches Q A P R (qr.of_dvd_left (dvd_mul_right ..)) (pr.of_dvd_left (dvd_mul_right ..))
    large count low N F
  rw [mul_right_comm r (q^a)]
  exact J.ge

theorem attained (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (qr:(r*p*h).Coprime q) (pr:(r*h).Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1))
    (low:r*(p+1)≤q^(k+1)+d+1)
    (N:0<h) (F:Compels r p d h)
    (cnt:u+v=p+1) (lab:Labels r h (u+v*q^a)) (budget:u*r+v≤q^(k+1))
    (range:Linear.Range q p) (small:q^k<p+1):
    (exactFormula (r*q^a*p)).factorization q=target q a k:=by
  apply le_antisymm (enough Q A P R qr pr large count low N F cnt lab budget)
  have B:k<Nat.clog q (p+1):=by
    by_contra! L
    exact small.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp L)
  apply le_trans _ (Extension.lower Q A P R (qr.of_dvd_left (dvd_mul_right ..))
    (pr.of_dvd_left (dvd_mul_right ..)) range large)
  exact Nat.add_le_add_left (by omega) _
end Torus.High
