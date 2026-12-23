import TorusFiveArborOrbitRayCastleReserve
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


open Indicator

theorem Reserve.join (R:0<r) (M:0<m) (P:0<p) (V:r.Coprime m)
    (F:Reserve r p (d/m) (u+v*m)) (G:Reserve m p (d/r) (u*r+v)):
    Reserve (r*m) p d (u+v):=by
  obtain ⟨x,X,I,B,L⟩:=F
  obtain ⟨y,Y,J,C,K⟩:=G
  have E:=(avoid I V)
  have D:=(avoid J E.symm).symm
  have T:=B.lift (Nat.mul_pos R M) P R (dvd_mul_right ..)
    (x:=d) (by rw [Nat.mul_div_cancel_left _ R])
  have U:=C.lift (Nat.mul_pos R M) P M (dvd_mul_left ..)
    (x:=d) (by rw [Nat.mul_div_cancel _ M])
  have Z:=(avoid J V.symm).symm
  refine ⟨x*y,Nat.mul_pos X Y,?_,T.mul U D,Mix.mix ((V.mul_right Z).mul_left (E.mul_right D)) L K⟩
  intro l Q W
  rcases Q.dvd_mul.mp W with H|H
  · exact dvd_mul_of_dvd_left (I _ Q H) _
  exact dvd_mul_of_dvd_right (J _ Q H) _

theorem reserve_upper (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (qr:(r*p).Coprime q) (pr:r.Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1))
    (low:r*(p+1)≤q^(k+1)+d+1)
    (cnt:u+v=p+1) (budget:u*r+v≤q^(k+1)) (F:Reserve r p d (u+v*q^a)):
    (exactFormula (r*q^a*p)).factorization q≤target q a k:=by
  obtain ⟨h,N,S,C,L⟩:=F
  exact High.enough Q A P R (qr.mul_left (avoid S (qr.of_dvd_left (dvd_mul_right ..))))
    (pr.mul_left (avoid S pr)) large count low N C cnt L budget

theorem reserve_exact (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (qr:(r*p).Coprime q) (pr:r.Coprime p)
    (large:2*(r*q^a)<p) (count:2*r≤q^(k+1))
    (low:r*(p+1)≤q^(k+1)+d+1)
    (cnt:u+v=p+1) (budget:u*r+v≤q^(k+1)) (F:Reserve r p d (u+v*q^a))
    (range:Linear.Range q p) (small:q^k<p+1):
    (exactFormula (r*q^a*p)).factorization q=target q a k:=by
  obtain ⟨h,N,S,C,L⟩:=F
  exact attained Q A P R (qr.mul_left (avoid S (qr.of_dvd_left (dvd_mul_right ..))))
    (pr.mul_left (avoid S pr)) large count low N C cnt L budget range small
end Torus.High
