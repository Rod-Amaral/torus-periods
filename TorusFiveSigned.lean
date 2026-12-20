import TorusFiveUniformTable

/-! Pair and triple sums of two-element sets in the five-element field. -/
namespace Torus.Five.Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def clear (t a b c : K) :=
  ∀ x y z : ℤ, (x=1 ∨ x= -1) → (y=1 ∨ y= -1) → (z=1 ∨ z= -1) →
    t ≠ x*a+y*b+z*c

theorem clear.turn {t a b c : K} (h : clear t a b c) : clear t c a b := by
  intro x y z hx hy hz e
  apply h y z x hy hz hx
  linear_combination e

theorem diff {t a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (ne : a^2 ≠ b^2)
    (h : ∀ x y : ℤ, (x=1 ∨ x= -1) → (y=1 ∨ y= -1) → t ≠ x*a+y*b) : t = 0 := by
  have step : ∀ t a b : K, a ≠ 0 → b ≠ 0 → a^2 ≠ b^2 →
      t ≠ a+b → t ≠ a-b → t ≠ -a+b → t ≠ -a-b → t = 0 := by decide +kernel
  apply step t a b ha hb ne
  · simpa using h 1 1 (Or.inl rfl) (Or.inl rfl)
  · simpa [sub_eq_add_neg] using h 1 (-1) (Or.inl rfl) (Or.inr rfl)
  · simpa using h (-1) 1 (Or.inr rfl) (Or.inl rfl)
  simpa [sub_eq_add_neg] using h (-1) (-1) (Or.inr rfl) (Or.inr rfl)

theorem clear.two {t a b : K} (h : clear t 0 a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (ne : a^2 ≠ b^2) : t = 0 := by
  apply diff ha hb ne
  intro x y hx hy
  simpa using h 1 x y (Or.inl rfl) hx hy

theorem clear.eq {t a b c : K} (h : clear t a b c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a^2 = b^2 := by
  by_contra ne
  have all (r : ℤ) (hr : r = 1 ∨ r = -1) : t-r*c = 0 := by
    apply diff ha hb ne
    intro x y hx hy e
    apply h x y r hx hy hr
    linear_combination e
  have u := all 1 (Or.inl rfl)
  have v := all (-1) (Or.inr rfl)
  push_cast at u v
  exact mul_ne_zero (by decide : (2:K) ≠ 0) hc (by linear_combination v-u)

theorem clear.zero {t a : K} (h : clear t a a a) (ha : a ≠ 0) : t = 0 := by
  have step : ∀ t a : K, a ≠ 0 → t ≠ a+a+a → t ≠ a → t ≠ -a → t ≠ -a-a-a → t = 0 :=
    by decide +kernel
  apply step t a ha
  · simpa using h 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · intro e
    apply h 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
    push_cast
    linear_combination e
  · intro e
    apply h (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    push_cast
    linear_combination e
  simpa [sub_eq_add_neg] using h (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)

theorem clear.swapSign {t a b c : K} (h : clear t a b c) : clear t (-a) b c := by
  intro x y z hx hy hz e
  apply h (-x) y z (by omega) hy hz
  simpa using e

theorem clear.triple {t a b c : K} (h : clear t a b c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : t=0 ∧ a^2=b^2 ∧ a^2=c^2 := by
  have e := h.eq ha hb hc
  have f := h.turn.eq hc ha hb
  refine ⟨?_,e,f.symm⟩
  have q : clear t a b a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp f with rfl|u
    · exact h
    rw [u] at h
    simpa using h.turn.swapSign.turn.turn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with rfl|u
  · exact q.zero ha
  rw [u] at q
  exact (show clear t a a a by simpa using q.turn.turn.swapSign.turn).zero ha

#print axioms clear.triple
end Torus.Five.Balanced
