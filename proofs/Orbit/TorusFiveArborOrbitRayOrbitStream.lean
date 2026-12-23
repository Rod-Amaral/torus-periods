import TorusFiveArborOrbitRayOrbitBlocked
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem stream (R:2≤r) (Y:2<y) (Q:Blocked r q) (L:close 1 y (q^(j+1))):
    ∃N:ℕ,∀z:ℕ,N<z → ∀i:ℕ,close (32*y) z (q^i) →
      ∃u v l:ℕ,Obstruction r y z (q^(j+1)) u v l:=by
  obtain ⟨P,G,X⟩:=Q
  unfold Recurrent at X
  push Not at X
  obtain ⟨A,M,V⟩:=X
  obtain ⟨J,F⟩:=short_prime (128*r*r*(q^A*y)) (by have :=P.pos;positivity)
  let b₀:=M+J+2*(r*q^A)+12*q+4+4096*r+2048
  refine ⟨3*(r*b₀)+8*r,fun z N i B=>?_⟩
  have E:close (32*y) (q^(j+i+1)) (q^(j+1)*z):=by
    rw [show j+i+1=j+1+i by omega,pow_add]
    exact close.scale ⟨B.2,B.1⟩ _
  have K:b₀≤q^(j+i+1)/r:=by
    apply (Nat.le_div_iff_mul_le (by omega:0<r)).mpr
    have :=(error_bounds Y L E).2.2.1
    have :=Nat.le_mul_of_pos_left z (show 0<y by omega)
    rw [mul_comm b₀ r]
    omega
  unfold b₀ at K
  obtain ⟨p,H,T,U⟩:=F (q^(j+i+1)/r) (by omega)
  obtain ⟨D,W⟩:=precision_prime R T U
  exact obstruction R Y (by omega) P G L E W (Nat.add_sub_of_le D.le)
    (Nat.sub_pos_of_lt D) H (by omega) (by omega) (by omega) (V p (by omega))
end Torus.High
