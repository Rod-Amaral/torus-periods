import TorusFiveArborOrbitRayQuotaPair
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem arm_ratio (M:2≤m) (H:0<h)
    (J:close (4*m) ((m+1)*h) x):m*h<x ∧ x<(m+2)*h:=by
  constructor
  · by_contra! L
    have :=Nat.mul_le_mul_right h M
    nlinarith only [J.1,Nat.mul_le_mul_left (4*m+1) L,H,this]
  apply Nat.lt_of_mul_lt_mul_left (a:=4*m)
  have :=Nat.mul_le_mul_right h M
  nlinarith only [J.2,H,this]

theorem arm_step (M:2≤m) (H:0<h) (O:Ordered m)
    (D:l∈m.primeFactors) (J:close (4*m) ((m+1)*h) (l^i)):
    ∃k:ℕ,m*h<l*l^k ∧ prior m l*l^k<m*h:=by
  obtain ⟨U,V⟩:=arm_ratio M H J
  cases i with
  | zero=>
    rw [pow_zero] at U
    have :=Nat.le_mul_of_pos_right m H
    omega
  | succ k=>
    rw [pow_succ'] at U V
    have K:=O _ D
    have L:=prior_bound D
    have B:prior m l*(m+2)≤l*m:=by
      nlinarith only [L,Nat.mul_le_mul_right m (show prior m l+1≤l from K)]
    refine ⟨k,U,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a:=l)
    have G:0<prior m l:=width_pos ..
    nlinarith only [Nat.mul_lt_mul_of_pos_left V G,Nat.mul_le_mul_right h B]

theorem next_room (M:2≤m) (O:Ordered m) (N:ℕ):
    ∃h:ℕ,h.Prime ∧ m<h ∧ N<h ∧ TailRoom m h:=by
  obtain ⟨L,F⟩:=short_prime (16*m) (by omega)
  obtain ⟨n,U,G⟩:=matching (by omega:0<m) (by omega:0<16*m) Nat.prime_two.pos
    ((m+N+L)*(m+1))
  let x:=2^n/(m+1)
  have X:m+N+L≤x:=(Nat.le_div_iff_mul_le (by omega:0<m+1)).mpr
    (U.trans (Nat.lt_two_pow_self (n:=n))).le
  obtain ⟨h,H,Y,V⟩:=F x (by omega)
  have B:2^n<(m+1)*h:=by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega:0<m+1)).mp Y
  have E:close (16*m) ((m+1)*h) (2^n):=by
    have D:16*m*h≤(16*m+1)*x:=by
      rw [Nat.mul_sub] at V
      rw [add_mul,one_mul];omega
    constructor
    · rw [mul_left_comm]
      have K:=(Nat.mul_le_mul_left (m+1) D)
      rw [mul_left_comm (m+1) (16*m+1)] at K
      exact K.trans (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
    exact Nat.mul_le_mul (by omega) B.le
  refine ⟨h,H,by omega,by omega,fun l D=>?_⟩
  obtain ⟨i,J⟩:=G l D
  rw [show 16*m=4*(4*m) by ring] at E J
  exact arm_step M H.pos O D (close.trans (by omega) E J)

end Torus.High
