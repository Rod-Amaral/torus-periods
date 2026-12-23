import TorusFiveBinaryState

namespace Torus.BinaryThree.Test16

variable {f : ℕ → ℕ} {s : List ℕ} {w p q : ℕ}

theorem run (a : Shape f) (xs : List ℕ) (order : ordered s xs) (h : State f s w p q) :
    fail xs w p q = false := by
  induction xs generalizing s w p q with
  | nil => rfl
  | cons x xs ih =>
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at order
    obtain ⟨⟨hx,he,hp⟩,ho⟩ := order
    apply Bool.eq_false_iff.mpr
    rw [Ne,fail,List.all_eq_true]
    intro all
    have d := all (f x) (h.candidate a hp)
    dsimp only at d
    rw [h.free a hx he,ih ho (h.put (a.size x) hx he)] at d
    simp at d

theorem sound (a : Shape f) : test (f 1) = false := by
  have empty : State f [] 0 0 0 := by
    constructor
    · simp
    · intro i;simp [read]
    · simp
    simp
  have one := empty.put (a.size 0) (by decide) (by decide)
  have both := one.put (a.size 1) (by decide) (by decide)
  simp only [a.zero,Nat.zero_shiftLeft,Nat.zero_or,Nat.zero_and] at both
  exact run a columns (by decide) both

theorem reject (h0 : test 0 = true) (h1 : test 1 = true) : ¬Transversal 3 := by
  intro t
  obtain ⟨f,h⟩ := normalized t
  have neg := sound h
  have e := h.one
  rcases (show f 1=0 ∨ f 1=1 by omega) with u|u
  · exact Bool.false_ne_true (neg.symm.trans ((congrArg test u).trans h0))
  exact Bool.false_ne_true (neg.symm.trans ((congrArg test u).trans h1))

#print axioms reject
end Torus.BinaryThree.Test16
