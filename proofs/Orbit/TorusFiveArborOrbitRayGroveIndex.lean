import TorusFiveArborOrbitRayGroveFits
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem precision_prime (R:2≤r) (Y:c/r<p) (T:128*r*r*n*(p-c/r)≤c/r):
    c<r*(p+1) ∧ 64*r*(r*n*(r*(p+1)-c))≤c:=by
  have B:=Nat.mul_div_le c r
  have K:r≤r*(p-c/r):=Nat.le_mul_of_pos_right _ (by omega)
  have D:r*(p+1)-c≤2*r*(p-c/r):=by
    rw [mul_add r p,mul_one,mul_assoc 2,mul_comm 2 (r*(p-c/r))]
    rw [Nat.mul_sub] at K ⊢
    omega
  constructor
  · have L:=(Nat.div_lt_iff_lt_mul (by omega:0<r)).mp Y
    rw [mul_comm] at L
    rw [mul_add r p,mul_one];omega
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ D)).trans
  have X:=(Nat.mul_le_mul_left r T).trans B
  nlinarith only [X]

theorem many_index (R:2≤r) (Q:q.Prime) (O:Ordered r) (Z:r<q) (A:0<a)
    (P:p.Prime) (large:2*(r*q^a)<p) (range:12*q+4≤p)
    (L:4096*r+2048≤p) (E:q^(k+1)+d=r*(p+1))
    (W:64*r*(r*q^a*d)≤q^(k+1)) (U:Ready r q) (H:aligned r (64*r) (q^k)):
    (exactFormula (r*q^a*p)).factorization q=target q a k ∧ Nat.clog q (p+1)=k+1:=by
  have V:3≤q^a:=(show 3≤q by omega).trans (Nat.le_self_pow A.ne' _)
  have C:=scale_wide R V L E W
  have N:=Nat.mul_le_mul_right (p+1) R
  have K:q^k<p+1:=by
    have B:=Nat.mul_lt_mul_of_pos_right Z (Nat.pow_pos Q.pos (n:=k))
    rw [←pow_succ'] at B
    exact Nat.lt_of_mul_lt_mul_left (B.trans_le (by rw [←E];omega))
  have J:p+1≤q^(k+1):=by omega
  constructor
  · have F:=reserve_of_fits P (by omega) (by omega) (many_fit R V L E W O U H)
    have G:=F.mono (show p+1-d+d*q^a≤p+1+q^a*d by rw [mul_comm d];omega)
    have B:(r*p).Coprime q:=(Nat.coprime_of_lt_prime (by omega) Z Q).symm.mul_left
      ((Nat.coprime_primes P Q).mpr (by omega))
    apply reserve_exact Q A P (by omega) B (Nat.coprime_of_lt_prime (by omega) (by omega) P).symm
      large (by omega) (by omega) (by omega) _ G (Or.inr range) K
    have :=Nat.mul_le_mul_right d R
    rw [Nat.sub_mul,mul_comm (p+1) r,mul_comm d r];omega
  apply le_antisymm ((Nat.clog_le_iff_le_pow Q.one_lt).mpr J)
  by_contra! h
  exact K.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp (by omega))
end Torus.High
