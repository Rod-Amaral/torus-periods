import TorusFiveArborOrbitRayOrbitClear
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def Saves (r q A p:ℕ):Prop :=
  p.Prime ∧ 2*(r*q^A)<p ∧ 12*q+4≤p ∧
  Nat.clog q (r*(p+1))=Nat.clog q (p+1)+1 ∧
  ∀a:ℕ,0<a → a≤A →
    (exactFormula (r*q^a*p)).factorization q=
    (exactFormula (q^a)).factorization q+(Nat.clog q (p+1)-1)

def Recurrent (r q:ℕ):Prop :=∀A N:ℕ,∃p:ℕ,N<p ∧ Saves r q A p

theorem rounded_pair (_R:2≤r) (Q:q.Prime) (Z:r<q) (D:q^(k+1)<r*(p+1))
    (Y:p+1≤q^(k+1)):
    Nat.clog q (p+1)=k+1 ∧ Nat.clog q (r*(p+1))=k+2:=by
  have K:q^k<p+1:=by
    have B:=Nat.mul_lt_mul_of_pos_right Z (Nat.pow_pos Q.pos (n:=k))
    rw [←pow_succ'] at B
    exact Nat.lt_of_mul_lt_mul_left (B.trans D)
  constructor
  · apply le_antisymm ((Nat.clog_le_iff_le_pow Q.one_lt).mpr Y)
    by_contra! h
    exact K.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp (by omega))
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow Q.one_lt).mpr
    rw [pow_succ' q (k+1)]
    exact Nat.mul_le_mul Z.le Y
  by_contra! h
  exact D.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp (by omega))

theorem save_of_gap (R:2≤r) (Q:q.Prime) (Z:r<q) (P:p.Prime)
    (large:2*(r*q^A)<p) (range:12*q+4≤p)
    (X:2≤x) (V:p+1≤64*x) (wide:129*(d+8*r)+257≤p) (Y:x≤p+1-d)
    (E:q^(k+1)+d=r*(p+1)) (D:0<d)
    (F:gap_free r x (p+1-d) (p+1+q^A*d)):
    Saves r q A p:=by
  have :=Nat.mul_le_mul_right (p+1) R
  have T:p+1≤q^(k+1):=by omega
  obtain ⟨L,H⟩:=rounded_pair R Q Z (by omega) T
  have C:(r*p).Coprime q:=(Nat.coprime_of_lt_prime (by omega) Z Q).symm.mul_left
    ((Nat.coprime_primes P Q).mpr (by omega))
  have B:r.Coprime p:=(Nat.coprime_of_lt_prime (by omega) (by omega) P).symm
  refine ⟨P,large,range,by omega,fun a G U=>?_⟩
  have J:=Nat.pow_le_pow_right Q.pos U
  have W:2*(r*q^a)<p:=(Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r J)).trans_lt large
  apply le_antisymm _ (Extension.lower Q G P (by omega) C B (Or.inr range) W)
  rw [L,Nat.add_sub_cancel]
  change _≤target q a k
  apply upper_from_gap Q G P R C B W (by omega) X V wide Y (by omega)
    (u:=p+1-d) (v:=d) (by omega)
  · have :=Nat.mul_le_mul_right d R
    rw [Nat.sub_mul,mul_comm (p+1) r,mul_comm d r];omega
  intro z M I
  apply (F z M I).mono
  rw [mul_comm d]
  exact Nat.add_le_add (Nat.sub_le ..) (Nat.mul_le_mul_right _ J)
end Torus.High
