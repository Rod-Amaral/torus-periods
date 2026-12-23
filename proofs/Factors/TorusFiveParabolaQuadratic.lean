import TorusFiveParabolaGraph

namespace Torus.Parabola
open TangentProof Finset
variable {p : ℕ} [Fact p.Prime] {f : ZMod p → ZMod p}
local notation "F" => ZMod p

theorem finite_diff (odd : 2<p) (arc : Arc (graph f)) :
    ∃ t : F → F, ∀ x y, 2*(f y-f x)=(t x+t y)*(y-x) := by
  choose t ht using miss f arc
  have coeff (x y : F) (ne : x≠y) :
      ((y-x)*(f y-f x-t x*(y-x))) * prodD (graph f) (pt f x) (pt f y) = 1 := by
    have e := identity arc (mem f x) (mem f y) ((inj f).ne ne)
    rw [normal,ht,prod_insert (by simp),prod_singleton,inv_neg,inv_one] at e
    simpa only [ev,pt,neg_mul,one_mul,neg_neg,mul_assoc] using e
  refine ⟨t,?_⟩
  intro x y
  by_cases ne : x=y
  · rw [ne];ring
  have e := coeff y x (Ne.symm ne)
  rw [flip (d:=2) odd (by rw [card]) (mem f x) (mem f y) ((inj f).ne ne)] at e
  have val : (y-x)*(f y-f x-t x*(y-x)) =
      (x-y)*(f x-f y-t y*(x-y))*(-1:F)^(2+1) := by
    apply mul_right_cancel₀ (prodD_ne arc (mem f x) (mem f y) ((inj f).ne ne))
    rw [coeff x y ne,mul_assoc _ ((-1:F)^(2+1)),e]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ne))
  linear_combination val

theorem quadratic (odd : 2<p) (arc : Arc (graph f)) :
    ∃ a b c : F, a ≠ 0 ∧ ∀ x, f x = a*x^2+b*x+c := by
  obtain ⟨t,h⟩ := finite_diff odd arc
  have two : (2:F)≠0 := by
    have nd : ¬p∣2 := fun d => Nat.not_le_of_lt odd (Nat.le_of_dvd (by decide) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  let a := (t 1-t 0)/2
  have eq (x : F) : f x = a*x^2+t 0*x+f 0 := by
    have lin : t x=(t 1-t 0)*x+t 0 := by
      linear_combination h 1 x + h 0 1 - h 0 x
    have r := h 0 x
    rw [lin] at r
    have e : 2*a=t 1-t 0 := mul_div_cancel₀ _ two
    apply mul_left_cancel₀ two
    linear_combination r - x^2*e
  refine ⟨a,t 0,f 0,?_,eq⟩
  intro zero
  have ne : (1:F)≠2 := by
    intro h
    have := congrArg (fun x : F => x-1) h
    norm_num at this
  apply arc _ (mem f 0) _ (mem f 1) _ (mem f 2) ((inj f).ne zero_ne_one)
    ((inj f).ne (Ne.symm two)) ((inj f).ne ne)
  simp only [det,pt]
  rw [eq 2,eq 1,zero]
  ring

#print axioms quadratic
end Torus.Parabola
