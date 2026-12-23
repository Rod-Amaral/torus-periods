import TorusFiveSpinSpan
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

structure Curve (p:ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  bend : a≠0

def height (D:Curve p) (x:F) := D.a*x^2+D.b*x+D.c
def delta (D:Curve p) (v:F) := v^2-height D v
def flip (D:Curve p) (v x:F) := v+delta D v/(x-v)
def jac (D:Curve p) (y v:F) :=
  D.a^2*(v-y)^2-D.a*(2*(1-D.a)*y-D.b)*(v-y)+(1-D.a)*delta D y
def offset (D:Curve p) (y v:F) := v+(jac D y v-delta D v)/(v-y)
def rev (y x:F) := (x-y)⁻¹

variable {D:Curve p}

theorem flip_inj (nz:delta D z≠0) : Function.Injective (flip D z) := by
  intro u v e
  have t : delta D z/(u-z)=delta D z/(v-z) := add_left_cancel e
  rw [div_eq_mul_inv,div_eq_mul_inv] at t
  simpa using inv_injective (mul_left_cancel₀ nz t)

theorem flip_ne (nz:delta D z≠0) (e:x≠z) : flip D z x≠z := by
  have m:flip D z z=z:=by simp [flip]
  exact fun h=>(flip_inj nz).ne e (h.trans m.symm)

theorem flip_twice (nz:delta D z≠0) (x:F) : flip D z (flip D z x)=x := by
  unfold flip
  rw [add_sub_cancel_left,div_div_eq_mul_div]
  field_simp
  ring

theorem rev_inj (y:F) : Function.Injective (rev y) := by
  intro a b e
  simpa using inv_injective (show (a-y)⁻¹=(b-y)⁻¹ from e)

theorem delta_flip (D:Curve p) (ne:z≠y) :
    delta D (flip D z y)*(z-y)^2 = delta D z*jac D y z := by
  have l:=sub_ne_zero.mpr ne.symm
  unfold flip jac delta height
  field_simp
  ring

#print axioms delta_flip
end
end Torus.Mirror.Spin
