import TorusFiveArborOrbitRayQuotaTail
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem scale_pair (R:2≤r) (A:0<n) (E:c+d=r*(p+1))
    (W:64*r*(r*(n*(r+1))*d)≤c)
    (J:aligned r (4*(4*r*r)) c):Paired r d (p+1+n*d) p:=by
  have B:4*(4*(4*r*r))*(r*n*d)≤c:=by
    apply le_trans _ W
    nlinarith only [Nat.zero_le (r*r*n*d)]
  obtain ⟨U,V⟩:=shifted_close (by positivity) A R E B
  intro l G
  obtain ⟨j,L⟩:=J l G
  exact ⟨j,close.trans (by positivity) U L,close.trans (by positivity) V L⟩

theorem quota_upper (R:2≤r) (Q:q.Prime) (C:r.Coprime q) (P:p.Prime)
    (large:2*(r*q^A)<p) (range:12*q+4≤p)
    (wide:129*(d+8*r)+257≤p)
    (E:q^(k+1)+d=r*(p+1)) (F:Reserve r p d (p+1+q^A*d))
    (G:0<a) (U:a≤A):
    (exactFormula (r*q^a*p)).factorization q≤target q a k:=by
  have :=Nat.mul_le_mul_right (p+1) R
  have D:=(C.mul_left ((Nat.coprime_primes P Q).mpr (by omega)))
  have B:r.Coprime p:=(Nat.coprime_of_lt_prime (by omega) (by omega) P).symm
  have J:=Nat.pow_le_pow_right Q.pos U
  have W:2*(r*q^a)<p:=(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r J)).trans_lt large
  apply reserve_upper Q G P (by omega) D B W (by omega) (d:=d) (by omega)
    (u:=p+1-d) (v:=d) (by omega)
  · have :=Nat.mul_le_mul_right d R
    rw [Nat.sub_mul,mul_comm (p+1) r,mul_comm d r];omega
  apply F.mono
  rw [mul_comm d]
  exact Nat.add_le_add (Nat.sub_le ..) (Nat.mul_le_mul_right _ J)

theorem quota_saves (R:2≤r) (Q:q.Prime) (Z:r<q) (P:p.Prime)
    (large:2*(r*q^A)<p) (range:12*q+4≤p)
    (wide:129*(d+8*r)+257≤p)
    (E:q^(k+1)+d=r*(p+1)) (D:0<d)
    (F:Reserve r p d (p+1+q^A*d)):Saves r q A p:=by
  have :=Nat.mul_le_mul_right (p+1) R
  have T:p+1≤q^(k+1):=by omega
  obtain ⟨L,H⟩:=rounded_pair R Q Z (by omega) T
  have C:r.Coprime q:=(Nat.coprime_of_lt_prime (by omega) Z Q).symm
  have B:r.Coprime p:=(Nat.coprime_of_lt_prime (by omega) (by omega) P).symm
  refine ⟨P,large,range,by omega,fun a G U=>?_⟩
  have J:=Nat.pow_le_pow_right Q.pos U
  have W:2*(r*q^a)<p:=(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r J)).trans_lt large
  apply le_antisymm _
    (Extension.lower Q G P (by omega)
      (C.mul_left ((Nat.coprime_primes P Q).mpr (by omega))) B (Or.inr range) W)
  rw [L,Nat.add_sub_cancel]
  exact quota_upper R Q C P large range wide E F G U

end Torus.High
