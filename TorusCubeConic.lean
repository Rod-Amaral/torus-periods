import TorusCubeField

/-! A triangle on y² = e(x²-d) has nonsquare product of its chord norms. -/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def Q (e x y : F) := y^2 - e*x^2
def bil (e x y u v : F) := y*v - e*x*u

variable {e d x y a b r s : ZMod p}

theorem chord (h : Q e x y = -e*d) (h' : Q e a b = -e*d) :
    2*bil e x y (a-x) (b-y) = -Q e (a-x) (b-y) := by
  unfold bil Q at *
  linear_combination h' - h

theorem nonzero_chord (he : e ≠ 0) (hd : ¬IsSquare d) (h : Q e x y = -e*d)
    (h' : Q e a b = -e*d) (diff : (x,y) ≠ (a,b)) : Q e (a-x) (b-y) ≠ 0 := by
  intro hz
  have B := chord h h'
  rw [hz,neg_zero] at B
  have h2 : (2:F) ≠ 0 := by
    intro ht
    have hc : ringChar F = 2 := by
      have hh : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using ht)
      rw [ZMod.ringChar_zmod_n]
      exact le_antisymm (Nat.le_of_dvd (by decide) hh) (Fact.out (p:=p.Prime)).two_le
    exact hd (FiniteField.isSquare_of_char_two hc d)
  have ho := (mul_eq_zero.mp B).resolve_left h2
  have hdet : x*(b-y) - y*(a-x) = 0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ he
    rw [mul_zero]
    unfold bil at ho
    unfold Q at hz
    linear_combination (y*(b-y)-e*x*(a-x))*ho - (y^2-e*x^2)*hz
  have ne : Q e x y ≠ 0 := by rw [h]; exact mul_ne_zero (neg_ne_zero.mpr he) (ns_ne hd)
  apply diff
  unfold bil at ho
  unfold Q at ne
  apply Prod.ext
  · apply mul_left_cancel₀ ne
    change (y^2-e*x^2)*x = (y^2-e*x^2)*a
    linear_combination y*hdet - x*ho
  · apply mul_left_cancel₀ ne
    change (y^2-e*x^2)*y = (y^2-e*x^2)*b
    linear_combination e*x*hdet - y*ho

set_option maxHeartbeats 800000 in
theorem triangle_eq (h : Q e x y = -e*d) (ha : Q e a b = -e*d) (hr : Q e r s = -e*d) :
    Q e (a-x) (b-y) * Q e (r-x) (s-y) * Q e (r-a) (s-b) =
    (2*e*((a-x)*(s-y)-(b-y)*(r-x)))^2 * d := by
  have gram (u v w z : F) :
      (2*bil e x y u v)^2 * Q e w z + (2*bil e x y w z)^2 * Q e u v -
      2*(2*bil e x y u v)*(2*bil e x y w z)*bil e u v w z =
      -4 * Q e x y * e * (u*z-v*w)^2 := by
    unfold bil Q
    ring
  have g := gram (a-x) (b-y) (r-x) (s-y)
  rw [chord h ha,chord h hr,h] at g
  rw [show Q e (r-a) (s-b) = Q e (a-x) (b-y) + Q e (r-x) (s-y) -
        2*bil e (a-x) (b-y) (r-x) (s-y) by unfold Q bil; ring]
  linear_combination g

theorem triangle (he : e ≠ 0) (hd : ¬IsSquare d) (h : Q e x y = -e*d)
    (ha : Q e a b = -e*d) (hr : Q e r s = -e*d)
    (xa : (x,y) ≠ (a,b)) (xr : (x,y) ≠ (r,s)) (ar : (a,b) ≠ (r,s)) :
    ¬IsSquare (Q e (a-x) (b-y) * Q e (r-x) (s-y) * Q e (r-a) (s-b)) := by
  have nz := mul_ne_zero (mul_ne_zero (nonzero_chord he hd h ha xa)
    (nonzero_chord he hd h hr xr)) (nonzero_chord he hd ha hr ar)
  rw [triangle_eq h ha hr] at nz ⊢
  apply ns_sq_mul hd
  intro hh
  simp [hh] at nz

end Torus.Cube
