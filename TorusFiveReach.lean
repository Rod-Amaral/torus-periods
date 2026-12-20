import TorusFiveNormalize

/-! Every nonhorizontal line through a double cell reaches a second row. -/
namespace Torus.Five.Profile
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → Row}

def Reach (f : K → Row) :=
  ∀ i y : K, weight (f i) y = 2 → ∀ s : K, s ≠ 0 →
    ∃ j, j ≠ i ∧ 0 < weight (f j) (y+s*(j-i))

theorem step : ∀ a w v : K, (a=0 ∧ w≠0 ∨ a=2 ∨ a= -2) → (v=1 ∨ v= -1) →
    ∃ d : K, d ≠ 0 ∧ (v+w*d-a*d^2 = 0 ∨ v+w*d-a*d^2 = 1 ∨ v+w*d-a*d^2 = -1) := by
  decide +kernel

theorem reach_shape (h : Shape f) : Reach f := by
  obtain ⟨a,b,c,shape⟩ := h
  intro i y dbl s sn
  let v := y-center (f i)
  let w := s-2*a*i-b
  have sg : v=1 ∨ v= -1 := by
    unfold weight at dbl
    split at dbl
    · contradiction
    split at dbl
    · next q =>
        rw [(shape i).1] at q
        unfold v
        rcases q with e|e
        · left;rw [e];ring
        right;rw [e];ring
    contradiction
  have hw : (a=0 ∧ w≠0 ∨ a=2 ∨ a= -2) := by
    rcases c with ⟨ea,eb⟩|u|u
    · exact Or.inl ⟨ea,by simp [w,ea,eb,sn]⟩
    · exact Or.inr (Or.inl u)
    exact Or.inr (Or.inr u)
  obtain ⟨d,dn,eq⟩ := step _ _ _ hw sg
  refine ⟨i+d,by simpa using dn,?_⟩
  have e : y+s*(i+d-i)-center (f (i+d)) = v+w*d-a*d^2 := by
    unfold v w
    rw [(shape (i+d)).2,(shape i).2]
    ring
  rw [← e] at eq
  unfold weight
  rw [(shape _).1]
  split
  · decide
  next ne =>
    rw [ite_eq_left (show y+s*(i+d-i) = center (f (i+d))+1 ∨ y+s*(i+d-i) = center (f (i+d))-1 by
      rcases eq with u|u|u
      · exact (ne (sub_eq_zero.mp u)).elim
      · left;linear_combination u
      right;linear_combination u)]
    decide

theorem scaling : ∀ i j : Row, ∃ r : Row, (i=j → r=0) ∧
    ∀ y, weight r y = weight j (center i+radius i*y) := by
  decide +kernel

theorem reach (h : Fits f) : Reach f := by
  choose g init eq using fun i => scaling (f 0) (f i)
  let C := center (f 0)
  let A := radius (f 0)
  have an : A ≠ 0 := Form.nonzero _
  have ok : Fits g := by
    intro s sn t
    apply minor (h (A*s) (mul_ne_zero an sn) (C+A*t))
    intro i
    rw [eq]
    exact le_of_eq (congrArg (weight (f i)) (by unfold A C;ring))
  have cov := reach_shape (shape ok (init 0 rfl))
  intro i y dbl s sn
  let v := (y-C)/A
  have e : C+A*v = y := by unfold v;rw [mul_div_cancel₀ _ an];ring
  have m : weight (g i) v = 2 := by rw [eq];change weight (f i) (C+A*v) = 2;rw [e,dbl]
  obtain ⟨j,ji,z⟩ := cov i v m (s/A) (div_ne_zero sn an)
  rw [eq] at z
  change 0 < weight (f j) (C+A*(v+s/A*(j-i))) at z
  rw [mul_add,← mul_assoc A (s/A),mul_div_cancel₀ s an,← add_assoc,e] at z
  exact ⟨j,ji,z⟩

#print axioms reach
end Torus.Five.Profile
