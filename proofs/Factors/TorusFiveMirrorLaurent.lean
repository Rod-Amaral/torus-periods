import TorusFiveMirrorExpansion
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}
variable {a b c d e : ZMod p}

theorem Laurent.secant (l : Laurent f a b c d e) (hx : x≠0) (hy : y≠0) (ne : x≠y) :
    slope f x y = (-a*x⁻¹-b)*x⁻¹*y⁻¹+(-a*x⁻¹)*y⁻¹^2+(d+e*x)+e*y := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne.symm)
  rw [line_eq _ ne,l.eq _ hx,l.eq _ hy]
  field_simp
  ring

theorem Laurent.operator (l : Laurent f a b c d e) (big : 3<p) (hx : x≠0) :
    B f x = -2*a*x⁻¹^2-b*x⁻¹+2*d*x+3*e*x^2 := by
  have g : (∑ i∈rest x,slope f x i) =
      ∑ i∈rest x, ((-a*x⁻¹-b)*x⁻¹*i⁻¹+(-a*x⁻¹)*i⁻¹^2+(d+e*x)+e*i) := by
    refine sum_congr rfl ?_
    intro y hy
    obtain ⟨ne,h0⟩ := mem_erase.mp hy
    exact l.secant hx (mem_erase.mp h0).1 ne.symm
  have h₁ := drop_sum (fun i:F => i⁻¹) (reciprocal_sum (by omega)) (by simp) hx
  have h₂ := drop_sum (fun i:F => i⁻¹^2) (reciprocal_sq big) (by simp) hx
  rw [B,delta,g,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    h₁,h₂,rest_const hx,rest_sum (by omega) hx]
  field_simp
  ring

theorem Laurent.residual (l : Laurent f a b c d e) (big : 3<p) (hx : x≠0) :
    x^2*W f x = -6*a-4*b*x-2*c*x^2+2*d*x^3+4*e*x^4 := by
  rw [W,l.operator big hx,l.eq _ hx]
  field_simp
  ring

#print axioms Laurent.residual
end Torus.Mirror
