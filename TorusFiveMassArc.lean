import TorusFiveMassLevels

/-! Three projected weight distributions cannot have masses at least
    eleven, eight and eight on an inclined line. -/
namespace Torus.Five.Profile.Mass
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {A B C : K → ℕ} {x y z : K}

theorem significant (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : ∀ i, A i ≤ 5) (b : ∀ i, B i ≤ 5) (c : ∀ i, C i ≤ 5)
    (pa : 11 ≤ ∑ i, A i) (pb : 8 ≤ ∑ i, B i) (pc : 8 ≤ ∑ i, C i)
    (law : ∀ v w : K, 0 < A (v*x+w) → 0 < B (v*y+w) → 0 < C (v*z+w) →
      A (v*x+w)+B (v*y+w)+C (v*z+w) ≤ 6) : False := by
  apply impossible a b c pa pb pc
  intro i j k hi hj hk sum
  unfold test3 count
  by_cases ea : (band A i).card=0
  · exact Or.inl ea
  by_cases eb : (band B j).card=0
  · exact Or.inr (Or.inl eb)
  by_cases ec : (band C k).card=0
  · exact Or.inr (Or.inr (Or.inl ec))
  have avoid : Avoid (scale (y-z) (band A i)) (scale (z-x) (band B j)) (scale (x-y) (band C k)) := by
    intro u hu v hv w hw eq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    let m := (s-r)/(y-x)
    let n := r-m*x
    have q : m*(y-x)=s-r := div_mul_cancel₀ _ (sub_ne_zero.mpr xy.symm)
    have e : m*(z-x)=t-r := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr xy.symm)
      rw [mul_right_comm,q]
      linear_combination eq
    have p : 0 < A (m*x+n) ∧ i ≤ A (m*x+n) := by
      rw [show m*x+n=r by unfold n;ring]
      exact ⟨hi.trans_le (mem_filter.mp hr).2,(mem_filter.mp hr).2⟩
    have d : 0 < B (m*y+n) ∧ j ≤ B (m*y+n) := by
      rw [show m*y+n=s by unfold n;linear_combination q]
      exact ⟨hj.trans_le (mem_filter.mp hs).2,(mem_filter.mp hs).2⟩
    have g : 0 < C (m*z+n) ∧ k ≤ C (m*z+n) := by
      rw [show m*z+n=t by unfold n;linear_combination e]
      exact ⟨hk.trans_le (mem_filter.mp ht).2,(mem_filter.mp ht).2⟩
    have := law m n p.1 d.1 g.1
    omega
  have bound := three_bound avoid
  simp only [scale_card (sub_ne_zero.mpr yz),scale_card (sub_ne_zero.mpr xz.symm),
    scale_card (sub_ne_zero.mpr xy)] at bound
  exact Or.inr (Or.inr (Or.inr (bound (Nat.pos_of_ne_zero ea) (Nat.pos_of_ne_zero eb)
    (Nat.pos_of_ne_zero ec))))

#print axioms significant
end Torus.Five.Profile.Mass
