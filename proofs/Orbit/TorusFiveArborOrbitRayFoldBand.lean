import TorusFiveArborOrbitRayFoldCenter
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def scaleCost (r:ℕ):=1024*r*r*r

theorem band_close (W:0<w) (D:0<d) (V:z≤2*d*w)
    (J:close (4*d) z h): z<h+w ∧ h<z+w:=by
  have T:=Nat.mul_pos D W
  rcases le_total z h with B|B
  · have K:=J.2
    rw [add_mul,one_mul] at K
    have X:=Nat.mul_le_mul_left (4*d) B
    constructor
    · omega
    apply Nat.lt_of_mul_lt_mul_left (a:=4*d)
    rw [mul_add,mul_assoc 4 _ w]
    rw [mul_assoc 2] at V
    omega
  have K:=J.1
  rw [add_mul,one_mul] at K
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=4*d)
    rw [mul_add]
    rw [mul_assoc 2] at V
    rw [mul_assoc 4 _ w]
    omega
  omega

theorem inside_scale (R:2≤r) (E:d=scaleCost r) (W:r≤w)
    (L:d*w≤z) (V:z≤2*d*w) (X:x=(z+2*w)/r) (I:x<p)
    (Y:16*d*(p-x)≤x):
    z+2*w<r*p ∧ r*p≤z+3*w ∧ 1024*r*r*w≤p:=by
  have D:0<d:=by rw [E,scaleCost];positivity
  have F:z+2*w<r*p:=by
    rw [mul_comm r p]
    rw [X] at I
    exact (Nat.div_lt_iff_lt_mul (by omega:0<r)).mp I
  have G:r*x≤z+2*w:=by rw [X];exact Nat.mul_div_le ..
  have H:=Nat.mul_le_mul_left r Y
  rw [mul_left_comm r (16*d),Nat.mul_sub r p x] at H
  have U:r*p-r*x≤w:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<16*d by omega)
    have :=Nat.le_mul_of_pos_left w D
    rw [mul_assoc 2] at V
    rw [mul_assoc 16 d w]
    omega
  refine ⟨F,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0<r by omega)
  rw [show r*(1024*r*r*w)=d*w by rw [E,scaleCost];ring]
  omega

end Torus.High
