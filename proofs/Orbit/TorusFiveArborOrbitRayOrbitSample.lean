import TorusFiveArborOrbitRayOrbitGrid
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem scale_sample (R:2≤r) (A:0<n) (Y:2<y) (Z:8*r≤z)
    (L:close 1 y c) (E:close (32*y) f (c*z))
    (W:64*r*(r*(n*y)*d)≤f) (V:f+d=r*t):
    Window r y z c (t-d) (t+n*d):=by
  obtain ⟨B,C,_,H⟩:=error_bounds Y L E
  have K:16*(r*(n*d))≤z:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*y by omega)
    have J:=Nat.le_mul_of_pos_left (r*(n*d)*y) (show 0<r by omega)
    nlinarith only [W,H,J,Nat.zero_le (y*z)]
  have G:=Nat.le_mul_of_pos_left d A
  have J:=Nat.mul_le_mul_left r G
  have :=Nat.le_mul_of_pos_left d (show 0<r by omega)
  apply grid_bounds R Y Z L
  · rw [Nat.mul_sub,←V]
    omega
  rw [Nat.mul_add,←V]
  omega

theorem interval_order (_Z:0<z) (R:2≤r) (H:c<f)
    (M:Window r y z c u v) (B:Window r y z f x w):v≤x:=by
  have U:=M.upper
  have V:=B.lower
  have W:=Nat.mul_le_mul_right z (show c+1≤f from H)
  rw [add_mul,one_mul] at W
  exact Nat.le_of_mul_le_mul_left (by omega:r*v≤r*x) (by omega)

theorem grid_large (R:2≤r) (Y:2<y) (Z:8*r≤z):2≤grid r y z:=by
  apply (Nat.le_div_iff_mul_le (by omega:0<4*r)).mpr
  have :=Nat.le_mul_of_pos_left z (show 0<y by omega)
  omega
end Torus.High
