import TorusFiveArborOrbitRayBandRestore
namespace Torus.Cutoff
open Finset
variable {a b d m n k p q t j r l h:ℕ}

open Ovals Extension
variable {S T:ℕ}


theorem Slice.cross (H:Slice m p h r) (hm:1<m) (P:p.Prime) (large:2*m<p)
    (hn:0<n) (Q:q.Prime) (co:p.Coprime (n*q))
    (F:tau (m*p) (n*p)<h) (B:h≤tau (m*p) (n*q*p)):
    n.factorization q<r.factorization q:=by
  by_contra! L
  have V:=Nat.mul_pos hn Q.pos
  have M:=hm.trans_le (Nat.le_mul_of_pos_right _ P.pos)
  have D:=(H.reduce hm P large _ V co).mp B
  apply F.not_ge (D.trans (mono_height M
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ V) P.pos) (Nat.mul_dvd_mul_right _ _)))
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ V).ne' hn.ne').mp
  intro i
  rw [Nat.factorization_gcd V.ne' H.1.ne',Finsupp.inf_apply]
  by_cases W:i=q
  · subst i;exact inf_le_of_right_le L
  have Y:q.factorization i=0:=by
    by_cases D:i.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd
        (fun v=>W ((Nat.prime_dvd_prime_iff_eq D Q).mp v))
    exact Nat.factorization_eq_zero_of_not_prime _ D
  rw [Nat.factorization_mul hn.ne' Q.ne_zero,add_apply,Y,add_zero]
  exact inf_le_left


theorem Slice.divides (H:Slice m p h r) (hm:1<m) (P:p.Prime) (large:2*m<p)
    (hn:0<n) (Q:q.Prime) (co:p.Coprime (n*q))
    (F:tau (m*p) (n*p)<h) (B:h≤tau (m*p) (n*q*p))
    (D:q^a∣n):q^(a+1)∣r:=by
  have X:=H.cross hm P large hn Q co F B
  have V:=(Q.pow_dvd_iff_le_factorization hn.ne').mp D
  exact (Q.pow_dvd_iff_le_factorization H.1.ne').mpr (by omega)

end Torus.Cutoff
