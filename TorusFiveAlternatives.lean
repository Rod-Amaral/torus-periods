import TorusFiveSigns

/-! The sign constraints follow from the four possible choices of a point in each pair. -/
namespace Torus.Five.Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def Avoids (r u v : K) :=
  r+u+2*v ≠ 0 ∧ r+u-2*v ≠ 0 ∧ r-u+2*v ≠ 0 ∧ r-u-2*v ≠ 0

theorem same {r u : K} (nz : u ≠ 0) (h : Avoids r u u) : r = 0 := by
  revert r u
  unfold Avoids
  decide +kernel

theorem first {r : K} (h : Avoids r 1 2) : Sign r := by
  revert r
  unfold Avoids Sign
  decide +kernel

theorem second {r : K} (h : Avoids r 2 1) : ∃ t, Sign t ∧ r = 2*t := by
  revert r
  unfold Avoids Sign
  decide +kernel

def splitPair (i : K) := if i=0 ∨ i=1 then (1:K) else 2

namespace Model
variable (M : Model)

theorem large (nz : M.L ≠ 0) {u : K} (unit : u ≠ 0)
    (h : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → Avoids (M.R i j) u u) : False := by
  have eq (i j) (a : i ≠ 0) (b : j ≠ 0) (c : i ≠ j) := same unit (h i j a b c)
  exact M.four_same nz
    (eq 1 2 (by decide) (by decide) (by decide))
    (eq 1 3 (by decide) (by decide) (by decide))
    (eq 2 1 (by decide) (by decide) (by decide))
    (eq 2 4 (by decide) (by decide) (by decide))
    (eq 3 1 (by decide) (by decide) (by decide))
    (eq 3 4 (by decide) (by decide) (by decide))
    (eq 4 2 (by decide) (by decide) (by decide))
    (eq 4 3 (by decide) (by decide) (by decide))

theorem mixed (h : ∀ i j, i ≠ j → Avoids (M.R i j) (splitPair i) (splitPair j)) : False := by
  have zero (i j : K) (ne : i ≠ j) (eq : splitPair i = splitPair j) : M.R i j = 0 := by
    have H := h i j ne
    rw [eq] at H
    exact same (by unfold splitPair;split <;> decide) H
  exact M.two_three
    (zero 0 1 (by decide) (by decide +kernel))
    (zero 1 0 (by decide) (by decide +kernel))
    (zero 2 3 (by decide) (by decide +kernel))
    (zero 2 4 (by decide) (by decide +kernel))
    (zero 3 2 (by decide) (by decide +kernel))
    (zero 3 4 (by decide) (by decide +kernel))
    (zero 4 2 (by decide) (by decide +kernel))
    (zero 4 3 (by decide) (by decide +kernel))
    (first (h 0 2 (by decide)))
    (first (h 0 3 (by decide)))
    (first (h 0 4 (by decide)))
    (first (h 1 4 (by decide)))
    (first (h 1 3 (by decide)))
    (first (h 1 2 (by decide)))
    (second (h 2 0 (by decide)))
    (second (h 2 1 (by decide)))
    (second (h 3 0 (by decide)))
    (second (h 3 1 (by decide)))
    (second (h 4 0 (by decide)))
    (second (h 4 1 (by decide)))

#print axioms large
#print axioms mixed
end Model
end Torus.Five.Balanced
