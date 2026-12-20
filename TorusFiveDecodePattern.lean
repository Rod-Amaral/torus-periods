import TorusFiveNoPattern
import TorusFiveDecode

/-! The exceptional output of the scan is exactly the previously
    excluded pattern of masses eleven, eight and six. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K → K} {A b c : K}

theorem seen_value (an : A ≠ 0) (b c i k : K) :
    ∃ z, 0 < (pattern f b c A 1 i).get z ∧ f (b+1*i) k=c+A*z := by
  obtain ⟨z,hz⟩ := (shift c A an).surjective (f (b+1*i) k)
  change c+A*z=f (b+1*i) k at hz
  refine ⟨z,?_,hz.symm⟩
  rw [read f an]
  exact card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hz.symm⟩⟩

theorem decoded_pattern (an : A ≠ 0) (first : pattern f b c A 1 0=one 3)
    (tail : ∀ i, i ≠ 0 → pattern f b c A 1 i=sideV) :
    Pattern f b (c+A) A := by
  have two : c+A+A=c+A*2 := by ring
  have minus : c+A-A=c := by ring
  have at0 (z : K) : (fiber (f b) (c+A*z)).card=(one 3).get z := by
    simpa only [first,one_mul,add_zero] using (read f an b c 1 0 z).symm
  refine ⟨an,⟨?_,?_⟩,?_⟩
  · simpa only [mul_one] using (at0 1).trans (show (one 3).get 1=2 by decide)
  · intro k
    obtain ⟨z,hz,e⟩ := seen_value (f:=f) an b c 0 k
    rw [first] at hz
    rw [one_mul,add_zero] at e
    have choices : ∀ z, 0 < (one 3).get z → z=0 ∨ z=1 := by decide +kernel
    rcases choices z hz with rfl|rfl <;> simp [e,minus]
  intro j ne
  obtain ⟨i,hi⟩ := (shift b 1 one_ne_zero).surjective j
  change b+1*i=j at hi
  subst j
  have nz : i ≠ 0 := by rintro rfl;exact ne (by simp)
  have atj (z : K) : (fiber (f (b+1*i)) (c+A*z)).card=sideV.get z :=
    (read f an b c 1 i z).symm.trans (congrArg (fun r : V => r.get z) (tail i nz))
  rw [minus,two]
  refine ⟨by simpa using an,?_,?_,?_,?_,?_,?_⟩
  · intro e;apply an;linear_combination -e
  · exact fun e => (mul_ne_zero an (by decide : (2:K) ≠ 0)) (by linear_combination -e)
  · simpa only [mul_one] using (atj 1).trans (show sideV.get 1=1 by decide)
  · simpa only [mul_zero,add_zero] using (atj 0).trans (show sideV.get 0=2 by decide)
  · exact (atj 2).trans (by decide)
  intro k
  obtain ⟨z,hz,e⟩ := seen_value (f:=f) an b c i k
  rw [tail i nz] at hz
  have choices : ∀ z, 0 < sideV.get z → z=0 ∨ z=1 ∨ z=2 := by decide +kernel
  rcases choices z hz with rfl|rfl|rfl <;> rw [e] <;> simp

#print axioms decoded_pattern
end Torus.Five.Profile.Test
