import TorusFiveArborOrbitRayBandLast
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}


open Extension

theorem below_square (hm:1<m) (P:p.Prime) (large:2*m<p) (hn:0<n) (G:¬p^2∣n):
    tau (m*p) n≤m*(p+1):=by
  have E:=(Nat.coprime_of_lt_prime (by omega:m≠0) (by omega) P).symm
  have F:0<m:=by omega
  by_cases D:p∣n
  · obtain ⟨s,rfl⟩:=D
    have V:¬p∣s:=fun H=>G (by rw [sq];exact Nat.mul_dvd_mul_left _ H)
    rw [mul_comm p s]
    exact plane_bound P F (Nat.pos_of_mul_pos_left hn)
      (E.mul_left (P.coprime_iff_not_dvd.mpr V).symm) (by omega)
  rw [transpose_tau (Nat.mul_pos F P.pos) hn,strip _ _ _ hn F P.pos
    ((P.coprime_iff_not_dvd.mpr D).symm.mul_left E),transpose_tau hn F]
  exact (tau_bound _ _).trans (by rw [mul_comm 2 m];exact Nat.mul_le_mul_left m (by omega))

theorem above_square (hm:1<m) (P:p.Prime) (large:2*m<p) (hn:0<n):
    tau (m*p) (p^2*n)=p*tau m n:=by
  have E:=(Nat.coprime_of_lt_prime (by omega:m≠0) (by omega) P).symm
  let s:=ordCompl[p] n
  let j:=n.factorization p
  have V:0<s:=Nat.ordCompl_pos p hn.ne'
  have X:Nat.Coprime s p:=(Nat.coprime_ordCompl P hn.ne').symm
  have Y:s*p^j=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n p)
  have Z:tau m n=tau m s:=by
    rw [←Y]
    exact strip _ _ _ (by omega) V (Nat.pow_pos P.pos) ((E.mul_left X).pow_right _)
  rw [Z,←Y,show p^2*(s*p^j)=s*p^(2+j) by ring]
  exact big_prime P (by omega) V (E.mul_left X) large (by omega)

theorem clip_scaled (P:0<p) (u v h:ℕ):
    max h (p*u)=max h (p*v) ↔ max (h/p) u=max (h/p) v:=by
  have X:u≤h/p ↔ p*u≤h:=by rw [Nat.le_div_iff_mul_le P,mul_comm u]
  have Y:v≤h/p ↔ p*v≤h:=by rw [Nat.le_div_iff_mul_le P,mul_comm v]
  have E:p*u=p*v ↔ u=v:=Nat.mul_right_inj P.ne'
  omega

end Torus.Cutoff
