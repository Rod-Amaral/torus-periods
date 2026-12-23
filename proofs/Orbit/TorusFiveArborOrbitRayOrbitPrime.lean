import TorusFiveArborOrbitRayOrbitIntervals
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem prime_in_window (R:2≤r) (Q:q.Prime) (D:r<q) (V:0<b) (A N:ℕ):
    ∃K:ℕ,∀k:ℕ,K<k → ∃p:ℕ,p.Prime ∧ N<p ∧ q^(k+1)<r*(p+1) ∧
      b*q^A*(r*(p+1)-q^(k+1))≤q^(k+1):=by
  obtain ⟨L,F⟩:=short_prime (128*r*r*(b*q^A)) (by have :=Q.pos;positivity)
  refine ⟨L+N,fun k H=>?_⟩
  have K:q^k≤q^(k+1)/r:=by
    apply (Nat.le_div_iff_mul_le (by omega:0<r)).mpr
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ D.le
  have :=Nat.lt_pow_self (n:=k) Q.one_lt
  obtain ⟨p,P,Y,T⟩:=F (q^(k+1)/r) (by omega)
  obtain ⟨J,W⟩:=precision_prime R Y T
  refine ⟨p,P,by omega,J,?_⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega:0<r))).trans
    ((Nat.le_mul_of_pos_left _ (by omega:0<64*r)).trans W)

theorem Protected.recurrent (R:2≤r) (Q:q.Prime) (D:r<q) (H:Protected r q):
    Recurrent r q:=by
  obtain ⟨B,V,G⟩:=H
  intro A N
  obtain ⟨K,F⟩:=prime_in_window R Q D V A N
  obtain ⟨k,X,W⟩:=G K
  obtain ⟨p,P,Y,Z,L⟩:=F k X
  exact ⟨p,Y,W A p P Z L⟩
end Torus.High
