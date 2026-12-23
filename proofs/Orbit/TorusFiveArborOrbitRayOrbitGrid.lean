import TorusFiveArborOrbitRayOrbitSave
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


def grid (r y z:ℕ):=y*z/(4*r)

structure Window (r y z c u v:ℕ):Prop where
  lower:4*(c*z)≤4*(r*u)+z
  upper:4*(r*v)≤4*(c*z)+z
  base:grid r y z≤u
  high:v≤64*grid r y z

theorem error_bounds (Y:2<y) (L:close 1 y c) (E:close (32*y) n (c*z)):
    16*(c*z)≤16*n+z ∧ 16*n≤16*(c*z)+z ∧ y*z≤3*n ∧ n≤3*(y*z):=by
  unfold close at L E
  have B:=Nat.mul_le_mul_right z (show c≤2*y by omega)
  rw [mul_assoc] at B
  have G:=Nat.mul_le_mul_right z (show y≤2*c by omega)
  rw [mul_assoc] at G
  have X:16*n≤16*(c*z)+z:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*y by omega)
    rw [mul_add]
    nlinarith only [E.1,B]
  have V:16*(c*z)≤16*n+z:=by
    rcases le_total n (c*z) with H|H
    · apply Nat.le_of_mul_le_mul_left _ (show 0<2*y by omega)
      rw [mul_add]
      nlinarith only [E.2,H,B]
    omega
  have :=Nat.le_mul_of_pos_left z (show 0<y by omega)
  omega

theorem grid_bounds (R:2≤r) (Y:2<y) (Z:8*r≤z)
    (L:close 1 y c) (V:4*(c*z)≤4*(r*u)+z) (W:4*(r*v)≤4*(c*z)+z):
    Window r y z c u v:=by
  unfold close at L
  have B:=Nat.mul_le_mul_right z (show c≤2*y by omega)
  rw [mul_assoc] at B
  have G:=Nat.mul_le_mul_right z (show y≤2*c by omega)
  rw [mul_assoc] at G
  have :=Nat.le_mul_of_pos_left z (show 0<y by omega)
  have D:0<4*r:=by omega
  refine ⟨V,W,?_,?_⟩
  · apply (Nat.div_le_iff_le_mul D).mpr
    rw [mul_comm u,mul_assoc]
    omega
  have K:y*z<(grid r y z+1)*(4*r):=(Nat.div_lt_iff_lt_mul D).mp (Nat.lt_succ_self _)
  rw [mul_comm _ (4*r),mul_add,mul_one,mul_assoc 4] at K
  apply Nat.le_of_mul_le_mul_left _ (show 0<r by omega)
  rw [mul_left_comm r 64]
  omega
end Torus.High
