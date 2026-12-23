import TorusFiveArborOrbitRayCutSelector
namespace Torus.ArcHeight
open Finset Cutoff Indicator
variable {a b d m n k p q t j r l h s u v T:ℕ}


def level (q a p n:ℕ):ℕ:=
  if p^2∣n then 2*(q^a*p) else if q∣n then q^a*(p+1) else p+1

def Mark (q a p n:ℕ):Prop:=level q a p n≤tau (q^a*p) n

theorem top_needs_p (Q:q.Prime) (a:ℕ) (P:p.Prime) (V:2<p) (hn:0<n)
    (F:2*(q^a*p)≤tau (q^a*p) n):p^2∣n:=by
  have R:=full_dvd P (by decide:0<1) (Nat.pow_pos Q.pos (n:=a)) hn (by rwa [pow_one])
  rwa [pow_one,formula_odd_prime p P V,Nat.factorization_pow_self P] at R

theorem top_needs_q (Q:q.Prime) (A:0<a) (P:p.Prime) (C:q.Coprime p)
    (hn:0<n) (F:2*(q^a*p)≤tau (q^a*p) n):q∣n:=by
  by_contra D
  have Z:=(Q.coprime_iff_not_dvd.mpr D).symm.pow_right a
  rw [mul_comm (q^a),strip_width P.pos hn (Nat.pow_pos Q.pos) (C.symm.pow_right _) Z] at F
  have J:=Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow A.ne' Q.one_lt) P.pos
  rw [mul_one] at J
  have :=tau_bound p n
  omega

theorem mark_p (Q:q.Prime) (a:ℕ) (P:p.Prime) (V:2<p) (C:q.Coprime p):
    Mark q a p p:=by
  have D:¬p^2∣p:=fun X=>by
    have :=(P.pow_dvd_iff_le_factorization P.ne_zero).mp X
    rw [P.factorization_self] at this
    omega
  have Y:¬q∣p:=Q.coprime_iff_not_dvd.mp C
  have Z:=C.symm.pow_right a
  unfold Mark level
  rw [ite_eq_right D,ite_eq_right Y,mul_comm (q^a),strip_width P.pos P.pos (Nat.pow_pos Q.pos) Z Z,plane _ P V]

theorem mark_square (Q:q.Prime) (A:0<a) (P:p.Prime) (V:2<p) (C:q.Coprime p)
    (H:Returns (Mark q a p) T):p^2∣T:=by
  by_contra F
  have D:=mt (P.pow_dvd_iff_le_factorization H.1.ne').mpr F
  have Y:¬p∣q:=P.coprime_iff_not_dvd.mp C.symm
  have G:=Nat.mul_pos H.1 Q.pos
  have X:ordProj[p] (T*q)∣p:=by
    rw [Nat.factorization_mul H.1.ne' Q.ne_zero,add_apply,
      Nat.factorization_eq_zero_of_not_dvd Y,add_zero]
    apply (P.pow_dvd_iff_le_factorization P.ne_zero).mpr
    rw [P.factorization_self]
    omega
  let s:=p/ordProj[p] (T*q)
  have W:0<s:=Nat.div_pos (Nat.le_of_dvd P.pos X) (Nat.ordProj_pos _ _)
  have E:s*ordProj[p] (T*q)=p:=Nat.div_mul_cancel X
  obtain ⟨k,R⟩:=revisit P W G 2
  rw [E,mul_assoc T] at R
  have J:=(H.shift P.pos (q*k)).mpr (mark_p Q a P V C)
  unfold Mark level at J
  rw [ite_eq_left ((dvd_mul_left ..).trans R)] at J
  have U:=top_needs_q Q A P C (Nat.add_pos_left P.pos _) J
  exact Q.coprime_iff_not_dvd.mp C
    ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_mul_right ..) T)).mpr U)

end Torus.ArcHeight
