import TorusFiveArborOrbitRayCutTrim
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem full_dvd (Q:q.Prime) (A:0<a) (hr:0<r) (hn:0<n)
    (F:2*(r*q^a)≤tau (r*q^a) n):
    ordProj[q] (exactFormula (q^a)) ∣ n:=by
  have Y:=tau_mul_upper (Nat.pow_pos Q.pos (n:=a)) hn hr
  rw [mul_comm (q^a) r,primary Q a hn] at Y
  have D:=F.trans Y
  rw [show 2*(r*q^a)=r*(2*q^a) by ring] at D
  have W:=le_antisymm (tau_bound _ _) (Nat.le_of_mul_le_mul_left D hr)
  exact (Q.pow_dvd_iff_le_factorization hn.ne').mpr ((power_full_iff Q A).mp W)

theorem top_iff (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (E:(exactFormula (q^a)).factorization q=b)
    (B:tau (q^a*p) (q^b*p^2)=2*(q^a*p)) (hn:0<n):
    2*(q^a*p)≤tau (q^a*p) n ↔ q^b*p^2∣n:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  constructor
  · intro F
    apply ((C.pow_left b).pow_right 2).mul_dvd_of_dvd_of_dvd
    · have R:=full_dvd Q A P.pos hn (by rwa [mul_comm p])
      rwa [E] at R
    have R:=full_dvd P (by decide:0<1) (Nat.pow_pos Q.pos (n:=a)) hn (by rwa [pow_one])
    rwa [pow_one,formula_odd_prime p P V,Nat.factorization_pow_self P] at R
  intro D
  exact B.ge.trans (mono_height K (Nat.mul_pos (Nat.pow_pos Q.pos) (Nat.pow_pos P.pos)) D)

theorem recover_low (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (S:Sparse (q^a) p)
    (E:(exactFormula (q^a)).factorization q=b)
    (B:tau (q^a*p) (q^b*p^2)=2*(q^a*p))
    (W:tau (q^a*p) (q^b*p)<q^a*(p+1))
    (H:Period (q^a*p) (q^a*(p+1)) T):
    SetPeriod (q^a*p) T:=by
  have K:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos Q.pos (n:=a)))
  have F:b<T.factorization q:=lt_of_not_ge (fun D=>
    W.ne (plane_trim Q A P V C H D))
  have N:=Nat.mul_pos (Nat.pow_pos Q.pos (n:=b)) P.pos
  have Y:q^a*(p+1)≤tau (q^a*p) (q^b*p*p):=by
    rw [mul_assoc,←sq,B,show 2*(q^a*p)=q^a*(2*p) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have D:=H.cross K N P W Y
  have J:=P.factorization_pos_of_dvd N.ne' (dvd_mul_left ..)
  have G:q^b*p^2∣T:=((C.pow_left b).pow_right 2).mul_dvd_of_dvd_of_dvd
    ((Q.pow_dvd_iff_le_factorization H.1.ne').mpr F.le)
    ((P.pow_dvd_iff_le_factorization H.1.ne').mpr (by omega))
  apply (two_levels Q A P V C S).mpr
  refine ⟨⟨H.1,fun n hn=>?_⟩,H⟩
  rw [top_iff Q A P V C E B (Nat.add_pos_left hn _),top_iff Q A P V C E B hn]
  exact (Nat.dvd_add_iff_left G).symm

end Torus.ArcHeight
