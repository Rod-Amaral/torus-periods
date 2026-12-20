import TorusFiveCheck3
import TorusFiveCheck4
import TorusFiveCheck5
import TorusFiveChoices
import TorusFivePaint

/-! Any row containing a triple can serve as the first row in the test. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {c : K}

theorem anchor {r : V} (hr : r ∈ opts) (ha : 3 ≤ r.get 0)
    (hb : r.get 0 = 5 ∨ 0 < r.get 1) : check r = true := by
  have t : opts.all (fun v => decide (3 ≤ v.get 0 → (v.get 0 = 5 ∨ 0 < v.get 1) →
      v=one 3 ∨ v=one 4 ∨ v=one 5)) = true := by decide +kernel
  have w := of_decide_eq_true (List.all_eq_true.mp t _ hr) ha hb
  rcases w with rfl|rfl|rfl
  · exact balanced3
  · exact balanced4
  exact balanced5

theorem select (h : Clean f) (heavy : 3 ≤ (fiber f c).card) :
    ∃ A : K, A ≠ 0 ∧ check (vector (paint f c A)) = true := by
  have poss : ∃ A : K, A ≠ 0 ∧ ((fiber f c).card = 5 ∨ 0 < (fiber f (c+A)).card) := by
    by_cases q : ∀ i, f i = c
    · refine ⟨1,one_ne_zero,Or.inl ?_⟩
      simp [fiber,q,ZMod.card]
    push Not at q
    obtain ⟨i,hi⟩ := q
    refine ⟨f i-c,sub_ne_zero.mpr hi,Or.inr (card_pos.mpr ⟨i,?_⟩)⟩
    simp [fiber]
  obtain ⟨A,an,t⟩ := poss
  refine ⟨A,an,anchor (in_list (clean h c an)) ?_ ?_⟩
  · simpa only [vector_get,fiber_paint f c an,mul_zero,add_zero] using
      (show 3 ≤ (fiber f c).card from heavy)
  simpa only [vector_get,fiber_paint f c an,mul_zero,add_zero,mul_one] using t

#print axioms select
end Torus.Five.Profile.Test
