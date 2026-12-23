import TorusFiveArborOrbitRayGrovePair
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem price_square (W:0<w) (J:(4*w)^2*x≤(4*w+1)^2*y):
    w*x≤(w+1)*y:=by
  have B:w*(4*w+1)^2≤(w+1)*(4*w)^2:=by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0<(4*w)^2 by positivity)
  nlinarith only [Nat.mul_le_mul_left w J,Nat.mul_le_mul_right y B]

theorem close.trans (W:0<w) (A:close (4*w) x y) (B:close (4*w) y z):close w x z:=by
  constructor
  · apply price_square W
    nlinarith only [Nat.mul_le_mul_left (4*w) A.1,Nat.mul_le_mul_left (4*w+1) B.1]
  apply price_square W
  nlinarith only [Nat.mul_le_mul_left (4*w) B.2,Nat.mul_le_mul_left (4*w+1) A.2]

theorem close.mul (W:0<w) (A:close (4*w) x y) (B:close (4*w) u v):close w (x*u) (y*v):=by
  constructor
  · apply price_square W
    nlinarith only [Nat.mul_le_mul A.1 B.1]
  apply price_square W
  nlinarith only [Nat.mul_le_mul A.2 B.2]

theorem close.scale (A:close w x y) (n:ℕ):close w (n*x) (n*y):=by
  constructor
  · rw [mul_left_comm,mul_left_comm _ n y]
    exact Nat.mul_le_mul_left n A.1
  rw [mul_left_comm,mul_left_comm _ n x]
  exact Nat.mul_le_mul_left n A.2

theorem close.weaken (A:close w x y) (B:v≤w):close v x y:=by
  constructor
  · rcases le_total x y with h|h
    · exact Nat.mul_le_mul (by omega) h
    nlinarith only [A.1,B,h]
  rcases le_total y x with h|h
  · exact Nat.mul_le_mul (by omega) h
  nlinarith only [A.2,B,h]
end Torus.High
