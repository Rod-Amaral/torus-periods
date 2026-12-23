import TorusFiveTwentyFourSlices

/-! A small obstruction to flat eight-point transversals. -/
namespace Torus.TwentyFour

abbrev ok3 (i j k a b c : H) : Prop :=
  ∀ t : H, (b-a=t*(j-i) → c-a≠t*(k-i)) ∧ (j-i=t*(b-a) → k-i≠t*(c-a))

abbrev ok4 (a b c : H) : Prop :=
  ok3 0 2 4 0 a b ∧ ok3 0 2 6 0 a c ∧ ok3 0 4 6 0 b c ∧ ok3 2 4 6 a b c

abbrev extra (a b c x y : H) : Prop :=
  ok3 0 2 x 0 a y ∧ ok3 0 4 x 0 b y ∧ ok3 0 6 x 0 c y ∧
  ok3 2 4 x a b y ∧ ok3 2 6 x a c y ∧ ok3 4 6 x b c y

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option synthInstance.maxSize 4096 in
theorem small : ∀ a b c : H, 4*b=0 → 4*a=4*c → ok4 a b c → extra a b c 1 0 →
    (∀ y : H, extra a b c 3 y → 4*y=0) ∧
    (4*a=0 → 2*b≠0 ∧ ∀ y : H, extra a b c 5 y → 2*y=0) := by
  unfold ok4 extra ok3
  decide +kernel

structure Good (g : H → H) : Prop where
  zero : g 0 = 0
  one : g 1 = 0
  share : ∀ x, 4*g (x+4)=4*g x
  clear : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ok3 i j k (g i) (g j) (g k)

theorem Good.info {g : H → H} (h : Good g) :
    4*g 3 = 0 ∧ (4*g 2=0 → 2*g 4≠0 ∧ 2*g 5=0) := by
  have four : ok4 (g 2) (g 4) (g 6) := by
    refine ⟨?_,?_,?_,h.clear _ _ _ (by decide) (by decide) (by decide)⟩
    · simpa only [h.zero] using h.clear 0 2 4 (by decide) (by decide) (by decide)
    · simpa only [h.zero] using h.clear 0 2 6 (by decide) (by decide) (by decide)
    simpa only [h.zero] using h.clear 0 4 6 (by decide) (by decide) (by decide)
  have more (i : H) (hi : i=1 ∨ i=3 ∨ i=5) : extra (g 2) (g 4) (g 6) i (g i) := by
    have ne : 0 ≠ i ∧ 2 ≠ i ∧ 4 ≠ i ∧ 6 ≠ i := by
      rcases hi with rfl|rfl|rfl <;> decide
    refine ⟨?_,?_,?_,h.clear _ _ _ (by decide) ne.2.1 ne.2.2.1,
      h.clear _ _ _ (by decide) ne.2.1 ne.2.2.2,h.clear _ _ _ (by decide) ne.2.2.1 ne.2.2.2⟩
    · simpa only [h.zero] using h.clear 0 2 i (by decide) ne.1 ne.2.1
    · simpa only [h.zero] using h.clear 0 4 i (by decide) ne.1 ne.2.2.1
    simpa only [h.zero] using h.clear 0 6 i (by decide) ne.1 ne.2.2.2
  have b := h.share 0
  rw [zero_add,h.zero,mul_zero] at b
  have u := more 1 (.inl rfl)
  rw [h.one] at u
  have l := small _ _ _ b (h.share 2).symm four u
  exact ⟨l.1 _ (more 3 (by simp)),fun eq => ⟨(l.2 eq).1,(l.2 eq).2 _ (more 5 (by simp))⟩⟩

theorem no_flat {g : H → H} (h : Good g) (f : Good (fun x => g (1-x))) : False := by
  have b : 4*g 7=0 := (h.share 3).trans h.info.1
  have a : 4*g 2=0 := (h.share 2).symm.trans f.info.1
  exact (h.info.2 a).1 (f.info.2 b).2

#print axioms no_flat
end Torus.TwentyFour
