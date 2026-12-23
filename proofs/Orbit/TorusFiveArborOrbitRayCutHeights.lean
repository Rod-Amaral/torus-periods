import TorusFiveArborOrbitRayCutArithmetic
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem val_mul (Q:q.Prime) (C:r.Coprime q) (R:0<r) (k:ℕ):
    (r*q^k).factorization q=k:=by
  rw [Nat.factorization_mul R.ne' (Nat.pow_pos Q.pos).ne',add_apply,
    Nat.factorization_eq_zero_of_not_dvd (Q.coprime_iff_not_dvd.mp C.symm),
    Nat.factorization_pow_self Q,zero_add]

theorem power_full_at (Q:q.Prime) (A:0<a) (N:0<n):
    tau (q^a) n=2*q^a ↔ ordProj[q] (exactFormula (q^a))∣n:=by
  rw [primary Q a N,power_full_iff Q A,Q.pow_dvd_iff_le_factorization N.ne']

theorem prime_full_at (P:p.Prime) (V:2<p) (N:0<n):
    tau p n=2*p ↔ p^2∣n:=by
  have B:=power_full_at P Nat.one_pos N
  rwa [pow_one,formula_odd_prime p P V,Nat.factorization_pow_self P] at B

theorem top_q (Q:q.Prime) (A:0<a) (P:p.Prime) (C:q.Coprime p)
    (F:tau (q^a*p) (q^b*p^2)=2*(q^a*p)):
    tau (q^a) (q^b)=2*q^a:=by
  have N:=Nat.mul_pos (Nat.pow_pos Q.pos (n:=b)) (Nat.pow_pos P.pos (n:=2))
  have D:=full_dvd Q A P.pos N (by rw [mul_comm p,F])
  have G:=(Q.pow_dvd_iff_le_factorization N.ne').mp D
  rw [mul_comm (q^b),val_mul Q (C.symm.pow_left _) (Nat.pow_pos P.pos)] at G
  exact (power_full_iff Q A).mpr G

theorem top_p (Q:q.Prime) (a:ℕ) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (F:tau (q^a*p) (q^b*p^j)=2*(q^a*p)):2≤j:=by
  have N:=Nat.mul_pos (Nat.pow_pos Q.pos (n:=b)) (Nat.pow_pos P.pos (n:=j))
  have D:=top_needs_p Q a P V N F.ge
  have G:=(P.pow_dvd_iff_le_factorization N.ne').mp D
  rwa [val_mul P (C.pow_left _) (Nat.pow_pos Q.pos)] at G

theorem old_trim (Q:q.Prime) (A:0<a) (P:p.Prime) (C:q.Coprime p)
    (E:(exactFormula (q^a)).factorization q=b)
    (H:Period (q^a*p) (2*(q^a*p)) T) (D:T.factorization p≤j):
    tau (q^a*p) (q^b*p^j)=2*(q^a*p):=by
  have B:=(power_full_iff Q A).mpr E.le
  have K:=restore_one P Nat.one_pos (Nat.pow_pos Q.pos (n:=a)) (C.pow_left _)
    (Nat.pow_pos Q.pos (n:=b)) ((C.pow_left _).mul_left (C.pow_left _))
    (show Period (q^a*p^1) (p^1*tau (q^a) (q^b)) T by
      rwa [pow_one,B,show p*(2*q^a)=2*(q^a*p) by ring]) D
  rwa [pow_one,B,show p*(2*q^a)=2*(q^a*p) by ring] at K

end Torus.ArcHeight
