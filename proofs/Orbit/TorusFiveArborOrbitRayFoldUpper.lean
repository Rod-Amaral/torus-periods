import TorusFiveArborOrbitRayFold
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem Reserve.peel (Q:q.Prime) (A:0<a) (P:p.Prime) (R:0<r)
    (F:Reserve (r*q^a) p d t) (T:3≤t)
    (N:0<s) (C:(r*p*s).Coprime q) (H:(r*s).Coprime p)
    (B:2≤tau (r*p) (s*p))
    (W:r*q^a*(p+1)≤q^a*tau (r*p) (s*p)+d):Labels r s t:=by
  obtain ⟨h,_,_,V,L⟩:=F
  let k:=(exactFormula (q^a)).factorization q+(Nat.clog q (tau (r*p) (s*p))-1)
  have D:Labels (q^a) (q^k) (tau (r*p) (s*p)):=(Tall.label_capacity (k:=k) Q A B).mpr le_rfl
  have E:p.Coprime q:=(C.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
  have J:=(C.mul_left E)
  rw [mul_assoc (r*p) s p] at J
  have O:=(J.pow_right a).mul_right (J.pow_right k)
  have U:=D.product (Nat.mul_pos R P.pos) (Nat.mul_pos N P.pos)
    (Nat.pow_pos Q.pos) (Nat.pow_pos Q.pos) O
  rw [mul_right_comm r p,mul_right_comm s p] at U
  have Y:(r*q^a*(s*q^k)).Coprime p:=by
    rw [mul_mul_mul_comm]
    exact H.mul_left ((E.symm.pow_left a).mul_left (E.symm.pow_left k))
  have Z:=V (s*q^k) (Nat.mul_pos N (Nat.pow_pos Q.pos)) Y (by rw [U];exact W)
  have X:=(C.of_dvd_left (Nat.mul_dvd_mul (dvd_mul_right r p) (dvd_refl s)))
  exact project_labels R (Nat.pow_pos Q.pos) T ((X.pow_right _).mul_right (X.pow_right _)) Z L

theorem Reserve.applies (Q:q.Prime) (A:0<a) (P:p.Prime) (R:2≤r)
    (C:r.Coprime q) (W:2*(r*q^a)<p)
    (Y:d<p+1)
    (F:Reserve (r*q^a) p d (p+1+d))
    (H:r*q^a*(p+1)≤q^(a+(k+1))+d):
    (exactFormula (r*q^a*p)).factorization q≤target q a k:=by
  have M:=Nat.pow_pos Q.pos (n:=a)
  have B:=Nat.le_mul_of_pos_right r M
  have I:=Nat.mul_le_mul_right (p+1) R
  let g:=r*(p+1)-q^(k+1)
  have D:q^a*g≤d:=by
    rw [pow_add,mul_comm r (q^a),mul_assoc] at H
    unfold g
    rw [Nat.mul_sub]
    omega
  have X:=(Nat.le_mul_of_pos_left g M).trans D
  have U:2*r≤q^(k+1):=by unfold g at X;omega
  have Z:q<p:=(Nat.le_self_pow A.ne' _).trans_lt
    ((Nat.le_mul_of_pos_left _ (show 0<r by omega)).trans_lt (by omega))
  have G:=C.mul_left ((Nat.coprime_primes P Q).mpr Z.ne')
  have V:r.Coprime p:=(Nat.coprime_of_lt_prime (by omega) (by omega) P).symm
  apply (stage Q A P (by omega) G V W U).mpr
  intro s N J K E
  have T:=F.peel Q A P (by omega) (by omega) N K J (by omega) (by
    have B₀:=Nat.mul_le_mul_left (q^a) (show r*(p+1)≤tau (r*p) (s*p)+g by unfold g;omega)
    rw [mul_add (q^a),←mul_assoc,mul_comm (q^a) r] at B₀
    omega)
  have L:Labels r s (p+1-g+g*q^a):=T.mono (by rw [mul_comm g];omega)
  have O:(p+1-g)*r+g≤q^(k+1):=by
    have :=Nat.mul_le_mul_right g R
    rw [Nat.sub_mul,mul_comm (p+1) r,mul_comm g r]
    unfold g at *;omega
  have U₀:=Mix.plane_mix P (by omega) (by omega:0<r) N A Q K J
    (by omega:p+1-g+g=p+1) L O ((power_full_iff Q A).mpr le_rfl)
  rw [mul_right_comm r (q^a)]
  exact (Nat.mul_le_mul_left _ (plane_bound P (by omega) N J (by omega))).trans U₀.ge

end Torus.High
