import TorusFiveBuckets

/-! The terminal contradiction for five groups carrying a common heavy color.
    The hypotheses describe the two projections still required from the digit analysis. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem Rules.sparse {n : K → ℕ} (h : Rules n) (thick : ∀ i, 2 ≤ n i) : False := by
  have a := thick 0
  have b := thick 1
  have c := thick 2
  have d := thick 3
  have e := h.four 0 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega)
  omega

theorem View.sparse (V : View T) (ht : Valid T) (reg : V.regular)
    (thick : ∀ i, 2 ≤ (V.col i).card) : False := by
  have get (a : K) : ∃ i ∈ V.pts, (V.X i:K) = a := by
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (thick a))
    exact ⟨i,mem_filter.mp hi⟩
  obtain ⟨i,hi,ei⟩ := get 0
  obtain ⟨j,hj,ej⟩ := get 1
  exact (V.rules ht reg hi hj (by rw [ei,ej];exact zero_ne_one)).sparse thick

def sec (f : K → K) (i j : K) := (f j-f i)/(j-i)

theorem one_direction (B : K → K) (C : K → K → K)
    (cross : ∀ i j, i ≠ j → miss (C i) (sec B i j))
    (nonlinear : ∀ i s t, (∀ j, C i j = s*j+t) → False) :
    ∃ s t, (∀ i, B i = s*i+t) ∧ ∀ i, miss (C i) s := by
  let s := sec B 0 1
  have line (i : K) : B i = s*i+B 0 := by
    by_cases zero : i=0
    · simp [zero]
    have eq : sec B 0 i = s := by
      by_contra ne
      obtain ⟨a,b,h⟩ := affine (cross 0 i (Ne.symm zero)) (cross 0 1 zero_ne_one) ne
      exact nonlinear 0 a b h
    have e : s*(i-0) = B i-B 0 := by
      rw [← eq,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr zero)]
    linear_combination -e
  refine ⟨s,B 0,line,?_⟩
  intro i
  obtain ⟨j,n⟩ : ∃ j, i ≠ j := ⟨i+1,by simp⟩
  have eq : sec B i j = s := by
    rw [sec,div_eq_iff (sub_ne_zero.mpr n.symm),line j,line i]
    ring
  exact eq ▸ cross i j n

theorem terminal (ht : Valid T) (B : K → K) (C : K → K → K)
    (cross : ∀ i j, i ≠ j → miss (C i) (sec B i j))
    (inner : ∀ i s t, ∃ V : View T, V.regular ∧
      ∀ j, C i j = s*j+t → 2 ≤ (V.col j).card)
    (outer : ∀ s t, (∀ i, B i = s*i+t) → ∃ (V : View T) (v : K → K), V.regular ∧
      ∀ i j, C i j - s*j = v i → 2 ≤ (V.col i).card) : False := by
  have nonlinear (i s t : K) (e : ∀ j, C i j = s*j+t) : False := by
    obtain ⟨V,r,h⟩ := inner i s t
    exact V.sparse ht r (fun j => h j (e j))
  obtain ⟨s,t,line,m⟩ := one_direction B C cross nonlinear
  obtain ⟨V,v,r,h⟩ := outer s t line
  apply V.sparse ht r
  intro i
  obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp (m i) (v i)
  exact h i j hj

#print axioms terminal
end Torus.Five
