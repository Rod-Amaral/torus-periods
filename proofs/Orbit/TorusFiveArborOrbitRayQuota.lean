import TorusFiveArborOrbitRayTwinBands
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem shifted_close (W:0<w) (A:0<n) (R:2≤r) (E:c+d=r*t) (J:4*w*(r*n*d)≤c):
    close w (r*(t-d)) c ∧ close w (r*(t+n*d)) c:=by
  have B:=Nat.le_mul_of_pos_left d A
  have H:=Nat.mul_le_mul_left r B
  rw [←mul_assoc] at H
  have V:=(Nat.le_mul_of_pos_left d (by omega:0<r)).trans H
  have U:=Nat.le_mul_of_pos_left (r*n*d) W
  have X:=Nat.mul_le_mul_left w H
  have Y:=Nat.mul_le_mul_left w V
  rw [mul_assoc 4] at J
  rw [close,close,Nat.mul_sub,←E,Nat.mul_add r t,←E,←mul_assoc r n]
  simp only [add_mul,one_mul,Nat.mul_sub,Nat.mul_add]
  omega

theorem coverage (L:l.Prime) (R:2≤r) (J:r<l*l^k) (X:0<x)
    (H:close (4*r) (r*x) (l^j)) (Y:x≤t):
    l^j≤l^k*l^Nat.clog l t:=by
  rw [←pow_add]
  by_contra! h
  have U:k+Nat.clog l t<j:=by
    by_contra! I
    exact h.not_ge (Nat.pow_le_pow_right L.pos I)
  have D:=Nat.pow_le_pow_right L.pos (show k+Nat.clog l t+1≤j from U)
  rw [pow_succ',pow_add,←mul_assoc] at D
  have F:=Nat.mul_le_mul (show r+1≤l*l^k from J) (Y.trans (Nat.le_pow_clog L.one_lt _))
  have V:=Nat.mul_le_mul_left (4*r) (F.trans D)
  have Q:=Nat.mul_le_mul_right x R
  nlinarith only [H.2,V,Q,X]

theorem slack (R:2≤r) (K:0<h)
    (H:close (4*r) (r*x) (l^j))
    (W:4*r*y≤(4*r+1)*x)
    (G:l^j≤h*z) (T:u*h<r): y*u≤z:=by
  have E:close (4*r) (r*y) (r*x) ∨ y≤x:=by
    rcases le_total y x with Q|Q
    · exact Or.inr Q
    left
    exact close.scale ⟨W,(Nat.mul_le_mul (by omega) Q)⟩ _
  have M:r*(r*y)≤(r+1)*l^j:=by
    rcases E with H₀|H₀
    · exact (close.trans (by omega) H₀ H).1
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ H₀)).trans
      (H.weaken (by omega:r≤4*r)).1
  have D:=Nat.mul_le_mul_right y (show u*h+1≤r from T)
  apply Nat.le_of_mul_le_mul_left _ K
  apply Nat.le_of_mul_le_mul_left _ (by omega:0<r+1)
  nlinarith only [M,Nat.mul_le_mul_left (r+1) G,Nat.mul_le_mul_left (r+1) D,Nat.zero_le y]

end Torus.High
