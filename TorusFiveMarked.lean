import TorusFiveCommon

/-! A necessary condition on every digit pair of a valid width-125 table.
    At some input digit there cannot be both a marked and a second heavy group. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

def Layer.Double (L : Layer T) (i : K) :=
  ∃ h b, h ≠ b ∧ L.Marked i h ∧ L.Heavy i b

theorem Layer.sparse (L : Layer T) (ht : Valid T) (lev : L.d = 2) :
    ∃ i, ¬ L.Double i := by
  by_contra! all
  unfold Double at all
  choose f g ne marked heavy using all
  have pair (i a : K) (e : Entry f g i a) : L.Paired i a := by
    rcases e with rfl|rfl
    · exact ⟨(marked i).1,g i,(ne i).symm,heavy i⟩
    exact ⟨heavy i,f i,ne i,(marked i).1⟩
  have sep : Separated f g := by
    intro i j k s ji ki sn ej ek
    exact L.compareThree ht lev ji.symm ki.symm (pair i _ (Or.inl rfl)) (pair j _ ej)
      (pair k _ ek) sn rfl rfl (marked i)
  have f0 (i : K) := (pair i (f 0) (support ne sep 0 i _ (Or.inl rfl))).1
  have g0 (i : K) := (pair i (g 0) (support ne sep 0 i _ (Or.inr rfl))).1
  exact L.common ht lev g0 f0 (ne 0)

/-- For each residue a modulo 25 at least one branch avoids the heavy case. -/
theorem sparse125 (ht : Valid T) (a : ℤ) :
    ∃ i, ¬ (prefixLayer T a).Double i :=
  (prefixLayer T a).sparse ht rfl

theorem reduction125 (h : ∀ T : Data, Valid T →
    ∃ a : ℤ, ∀ i, (prefixLayer T a).Double i) :
    exactFormula 125 = 390625 := by
  rw [finite125]
  rintro ⟨T,ht⟩
  obtain ⟨a,rich⟩ := h T ht
  obtain ⟨i,no⟩ := sparse125 ht a
  exact no (rich i)

#print axioms sparse125
#print axioms reduction125
end Torus.Five
