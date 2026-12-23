import TorusFiveRowCurve
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

variable {a b c : ZMod p}

theorem size_same (eq : f x=f y) : rowSize f x=rowSize f y := by
  have same : Square.part f x = Square.part f y := by ext;simp [eq]
  rw [rowSize,rowSize,same]

theorem diff (hx : x∉regular f) (hy : y∈regular f) : f y≠f x := by
  intro eq
  apply hx
  rw [regular_iff,←size_same eq]
  exact regular_iff.mp hy

theorem Oblique.directions (h : Oblique f) (hx : x∉regular f) :
    Set.InjOn (slope f x) ↑(regular f) :=
  fun _ hu _ hv eq => h x (mem_filter.mpr ⟨mem_univ _,diff hx hu⟩)
    (mem_filter.mpr ⟨mem_univ _,diff hx hv⟩) eq

theorem Oblique.nonzero (h : Oblique f) (hx : x∉regular f) : factors f x 0≠0 := by
  have big : 2<rowSize f x := Nat.lt_of_not_ge (mt regular_iff.mpr hx)
  apply prod_ne_zero_iff.mpr
  intro i hi
  apply sub_ne_zero.mpr
  intro eq
  have z := (h.zero_absent x).mp (eq.symm ▸ hi)
  omega

theorem Curve.discriminant (v : Curve f a b c) (h : Oblique f)
    (hx : x∉regular f) (hy : y∈regular f) :
    let t := slope f x y
    (factors f x t)^2 =
      ((t-(2*a*x+b))^2-4*a*(a*x^2+b*x+c-f x))*t^(2*defects f x) := by
  have e := line_eq f (show x≠y from fun eq => hx (eq.symm ▸ hy))
  rw [v.pt _ hy] at e
  have k : (2*a*y+b-slope f x y)^2 = (slope f x y-(2*a*x+b))^2-4*a*(a*x^2+b*x+c-f x) := by
    linear_combination -4*a*e
  dsimp only
  rw [v.equation h hx hy,mul_pow,k,←pow_mul,mul_comm (defects f x) 2]

#print axioms Curve.discriminant
end Torus.RowGraph
