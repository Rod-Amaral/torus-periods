import TorusFiveArborOrbitRayGroveFirst
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem precision (R:2≤r) (A:0<n) (E:c+d=r*t) (W:64*r*(r*n*d)≤c):
    32*r*d≤t ∧ close (16*r) (r*(t-d)) c ∧ close (16*r) (r*(t+n*d)) c:=by
  have B:=Nat.le_mul_of_pos_left d A
  have D:=Nat.mul_le_mul_left r B
  rw [←mul_assoc] at D
  have U:=Nat.le_mul_of_pos_left d (show 0<r by omega)
  have J:=Nat.mul_le_mul_left r D
  rw [mul_assoc 64] at W
  have K:=Nat.le_mul_of_pos_left (r*n*d) (show 0<r by omega)
  have L:=Nat.mul_le_mul_left r U
  have Y:32*r*d≤t:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<r by omega)
    rw [←E,mul_assoc 32,mul_left_comm r 32]
    omega
  have Q:=Nat.le_mul_of_pos_left d (show 0<32*r by omega)
  have F:=Nat.mul_le_mul_left r (Q.trans Y)
  rw [←E] at F
  refine ⟨Y,?_,?_⟩
  · rw [close,Nat.mul_sub,←E,add_mul (16*r),one_mul,add_mul (16*r),one_mul,
      Nat.mul_sub (16*r),Nat.mul_add (16*r),mul_assoc 16 r (r*d),mul_assoc 16 r d]
    omega
  rw [close,Nat.mul_add,←E,←mul_assoc r n d,add_mul (16*r),one_mul,add_mul (16*r),one_mul,
    Nat.mul_add (16*r),Nat.mul_add (16*r) c d,mul_assoc 16 r (r*n*d),mul_assoc 16 r d]
  omega

theorem sufficient (R:2≤r) (U:close (4*r) (r*x) ((r+1)*y)) (Y:0<y):
    y<x ∧ r*x≤(r+2)*y:=by
  constructor
  · by_contra! h
    have H:=Nat.mul_le_mul_left ((4*r+1)*r) h
    nlinarith only [H,U.2,Nat.mul_pos (show 0<r by omega) Y]
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*r by omega)
  nlinarith only [U.1,Nat.mul_le_mul_right y R,Nat.zero_le y]
end Torus.High
