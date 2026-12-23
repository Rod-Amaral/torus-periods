import TorusFiveArborOrbitRayCastleStage
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


theorem reaches (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (qr:(r*p).Coprime q) (pr:r.Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1))
    (low:r*(p+1)≤q^(k+1)+d+1)
    (N:0<h) (F:Compels r p d h)
    (peak:q^a*(r*(p+1))≤tau (r*q^a*p) (h*p*q^(target q a k))):
    (exactFormula (r*q^a*p)).factorization q≤target q a k:=by
  apply (stage Q A P R qr pr large count).mpr
  intro s S D _ V
  have B:=F s S D (by omega)
  have :=Nat.mul_pos R (Nat.pow_pos Q.pos (n:=a))
  have M:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ this)
  have X:=mono_height M (Nat.mul_pos (Nat.mul_pos N P.pos) (Nat.pow_pos Q.pos))
    (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right B p) (q^(target q a k)))
  exact (Nat.mul_le_mul_left _ (plane_bound P R S D (by omega))).trans (peak.trans X)

theorem one_height (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (qr:(r*p).Coprime q) (pr:r.Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1))
    (low:r*(p+1)≤q^(k+1)+d+1)
    (N:0<h) (C:h.Coprime q) (F:Compels r p d h)
    (base:tau (r*p) (h*p)=r*(p+1)):
    (exactFormula (r*q^a*p)).factorization q≤target q a k ↔
      tau (r*q^a*p) (h*p*q^(target q a k))=q^a*(r*(p+1)):=by
  refine ⟨?_,fun H=>reaches Q A P R qr pr large count low N F H.ge⟩
  rw [mul_right_comm r (q^a)]
  intro H
  have B:=Nat.mul_pos R P.pos
  have M:=(Nat.one_lt_pow A.ne' Q.one_lt).trans_le (Nat.le_mul_of_pos_left _ B)
  have D:=(qr.of_dvd_left (dvd_mul_left ..))
  have U:=qr.mul_left (C.mul_left D)
  have E:=amplifies_of_period Q B A qr M (formula_period _ M).1.1 H
  rw [E.up Q B (Nat.mul_pos N P.pos) U M le_rfl,base]
end Torus.High
