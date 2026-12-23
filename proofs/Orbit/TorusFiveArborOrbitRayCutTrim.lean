import TorusFiveArborOrbitRayCutDual
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem full_square (P:p.Prime) (V:2<p):tau p (p^2)=2*p:=by
  have B:=power_full_iff (b:=2) P (by decide:0<1)
  rw [pow_one,formula_odd_prime p P V,Nat.factorization_pow_self P] at B
  exact B.mpr le_rfl

theorem plane_trim (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (H:Period (q^a*p) (q^a*(p+1)) T)
    (D:T.factorization q≤b):
    tau (q^a*p) (q^b*p)=q^a*(p+1):=by
  have J:=restore_one Q A P.pos C.symm P.pos (C.symm.mul_left C.symm)
    (show Period (p*q^a) (q^a*tau p p) T by rwa [plane _ P V,mul_comm p]) D
  rwa [plane _ P V,mul_comm p (q^a),mul_comm p (q^b)] at J

theorem top_trim (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (H:Period (q^a*p) (2*(q^a*p)) T)
    (D:T.factorization q≤b):
    tau (q^a*p) (q^b*p^2)=2*(q^a*p):=by
  have J:=restore_one Q A P.pos C.symm (Nat.pow_pos P.pos (n:=2))
    (C.symm.mul_left (C.symm.pow_left _))
    (show Period (p*q^a) (q^a*tau p (p^2)) T by
      rwa [full_square P V,mul_comm p (q^a),show q^a*(2*p)=2*(q^a*p) by ring]) D
  rwa [full_square P V,mul_comm p (q^a),mul_comm (p^2) (q^b),
    show q^a*(2*p)=2*(q^a*p) by ring] at J

theorem full_large (Q:q.Prime) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (L:2*q^a≤p) (B:tau (q^a) (q^b)=2*q^a):
    tau (q^a*p) (q^b*p^2)=2*(q^a*p):=by
  let _ : Fact p.Prime:=⟨P⟩
  have X:tau (p^1) (p^2)=2*p^1:=by rw [pow_one,full_square P V]
  have J:=Transfer.product (q^a) (q^b) 1 2 0 (by decide)
    (Nat.pow_pos Q.pos) (Nat.pow_pos Q.pos) ((C.pow_left _).mul_left (C.pow_left _))
    (by rw [B,pow_one];exact L) X
  rw [pow_one,B] at J
  exact J.trans (by ring)

end Torus.ArcHeight
