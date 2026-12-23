import TorusFiveMirrorQuadratic
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}

structure Laurent (f : F→F) (a b c d e : F) : Prop where
  eq : ∀ t:F, t≠0 → f t=a*t⁻¹^2+b*t⁻¹+c+d*t+e*t^2

theorem Both.expansion (h : Both f) (big : 3<p) :
    ∃ a b c d e, Laurent f a b c d e := by
  obtain ⟨⟨a,b,c,u⟩,⟨d,e,g,v⟩,⟨r,s,t,w⟩⟩ := h.quads big
  have four : (4:F)≠0 := by
    rw [show (4:F)=2^2 by norm_num]
    exact pow_ne_zero 2 (RowGraph.two_ne (by omega))
  refine ⟨a/4,(b+d)/4,(c+e+r)/4,(g+s)/4,t/4,?_⟩
  constructor
  intro x hx
  have y := kernel_self f x
  rw [kernel,u x hx,v x hx,w x hx] at y
  apply mul_left_cancel₀ (mul_ne_zero four (pow_ne_zero 2 hx))
  rw [←y]
  field_simp
  ring

theorem reciprocal_sum (odd : 2<p) : ∑ i:F, i⁻¹=0 := by
  exact (Equiv.sum_comp (Equiv.inv F) (fun u => u)).trans (field_sum odd)

theorem reciprocal_sq (big : 3<p) : ∑ i:F, i⁻¹^2=0 := by
  have g : ∑ i:F, i^2=0 := by
    have d := RowGraph.two_ne (p:=p) (by omega)
    have e := Equiv.sum_comp (Equiv.mulLeft₀ (2:F) d) (fun u => u^2)
    simp only [Equiv.mulLeft₀_apply,mul_pow,←mul_sum] at e
    apply mul_left_cancel₀ (three_ne big)
    linear_combination e
  exact (Equiv.sum_comp (Equiv.inv F) (fun u => u^2)).trans g

theorem drop_sum (g : F→F) (h : ∑ i, g i=0) (z : g 0=0) (hx : x≠0) :
    ∑ i∈rest x, g i = -g x := by
  have e := sum_erase_add (univ.erase (0:F)) g (show x∈univ.erase 0 by simp [hx])
  have k := sum_erase_add univ g (mem_univ 0)
  rw [h,z,add_zero] at k
  rw [k] at e
  exact eq_neg_of_add_eq_zero_left e

#print axioms Both.expansion
#print axioms reciprocal_sq
end Torus.Mirror
