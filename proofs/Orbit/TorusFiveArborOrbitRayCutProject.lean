import TorusFiveArborOrbitRaySignalReturns
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem primary (Q:q.Prime) (a:ℕ) (hn:0<n):
    tau (q^a) n=tau (q^a) (ordProj[q] n):=by
  let s:=ordCompl[q] n
  have E:ordProj[q] n*s=n:=Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have V:=(Nat.coprime_ordCompl Q hn.ne')
  have F:=strip _ _ _ (Nat.pow_pos Q.pos (n:=a)) (Nat.ordProj_pos n q)
    (Nat.ordCompl_pos q hn.ne') ((V.pow_left _).mul_left (V.pow_left _))
  rwa [E] at F

theorem top_value (hm:1<m) (H:Period m (2*m) T):tau m T=2*m:=by
  have X:=tau_full_period stabilize m (by omega)
  exact le_antisymm (tau_bound _ _) (H.descend hm (period_pos _) H.1 (Nat.gcd_dvd_right ..) X.ge)

theorem top_floor (Q:q.Prime) (ha:0<a) (hr:0<r)
    (H:Period (r*q^a) (2*(r*q^a)) T):tau (q^a) (ordProj[q] T)=2*q^a:=by
  have K:=(Nat.one_lt_pow ha.ne' Q.one_lt).trans_le (Nat.le_mul_of_pos_left _ hr)
  have W:=top_value K H
  have Y:=tau_mul_upper (Nat.pow_pos Q.pos (n:=a)) H.1 hr
  rw [mul_comm (q^a) r,W,primary Q a H.1,show 2*(r*q^a)=r*(2*q^a) by ring] at Y
  exact le_antisymm (tau_bound _ _) (Nat.le_of_mul_le_mul_left Y hr)

theorem restore_all (Q:q.Prime) (ha:0<a) (hr:0<r) (C:r.Coprime q) (hn:0<n)
    (H:Period (r*q^a) (q^a*tau r n) T) (D:T.factorization q≤n.factorization q):
    tau (r*q^a) n=q^a*tau r n:=by
  let s:=ordCompl[q] n
  have G:=Nat.ordCompl_pos q hn.ne'
  have V:=C.mul_left (Nat.coprime_ordCompl Q hn.ne').symm
  have E:s*ordProj[q] n=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  have X:=strip _ _ _ hr G (Nat.ordProj_pos n q) (V.pow_right _)
  rw [E] at X
  rw [X] at H
  have B:=restore_one Q ha hr C G V H D
  rwa [E,←X] at B

end Torus.ArcHeight
