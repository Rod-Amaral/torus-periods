import TorusFiveBinaryPartition

/-! Two old ovals cover each new one. An oval of size at least twelve
cannot draw private points from both. -/
namespace Torus.BinaryCases.Board
open Finset
variable {p k : ℕ} (D : Board p k)

def Only (i : Slot p) := ∀ r, D.row i ≠ r → D.tag i ∉ D.oval D.row r

theorem cover (w : Slot p → Bit) (r : Bit) :
    D.oval w r ⊆ D.oval D.row 0 ∪ D.oval D.row 1 := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have h := D.tag_in D.row i
  rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (D.row i) with e|e <;> rw [e] at h
  · exact mem_union_left _ h
  exact mem_union_right _ h

variable {D} {w : Slot p → Bit} {m : ℤ} {i j : Slot p}

theorem contained (part : D.Partition w) (r : Bit) :
    ∃ s, D.oval w r ⊆ D.oval D.row s := by
  by_contra! h
  obtain ⟨_,ha,ca,_⟩ := size part r
  have low (s) : (D.oval D.row s ∩ D.oval w r).card ≤ 4 := by
    obtain ⟨_,hb,cb,_⟩ := size D.rows s
    have le := overlap D.hp D.ho _ _ hb ha cb ca.le (by rw [ca];have := D.ho;omega) (h s)
    rw [ca] at le
    omega
  have sub : D.oval w r ⊆ (D.oval D.row 0 ∩ D.oval w r) ∪
      (D.oval D.row 1 ∩ D.oval w r) := by
    intro x hx
    rcases mem_union.mp (D.cover w r hx) with a|a
    · exact mem_union_left _ (mem_inter.mpr ⟨a,hx⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨a,hx⟩)
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (low 0) (low 1)))
  have := D.large
  omega

theorem next_pair (pref : D.Prefix m) (a : D.Only i) (b : D.Only j)
    (diff : D.row i ≠ D.row j) : D.digit m i = D.digit m j := by
  by_contra ne
  have e : D.turned m 1 i = D.turned m 1 j := by
    exact (show ∀ x y u v : Bit, x ≠ y → u ≠ v → x-1*u = y-1*v by decide) _ _ _ _ diff ne
  obtain ⟨s,h⟩ := contained (turn_partition pref 1) (D.turned m 1 i)
  have ra : D.row i = s := by
    by_contra n
    exact a s n (h (D.tag_in _ _))
  have rb : D.row j = s := by
    by_contra n
    rw [e] at h
    exact b s n (h (D.tag_in _ _))
  exact diff (ra.trans rb.symm)

theorem opposite (a : D.Only i) : ∃ j, D.Only j ∧ D.row i ≠ D.row j := by
  obtain ⟨s,ne⟩ : ∃ s : Bit, D.row i ≠ s :=
    (show ∀ x : Bit, ∃ s, x ≠ s by decide) _
  have sub : ¬ D.oval D.row s ⊆ D.oval D.row (D.row i) := by
    intro h
    have eq := eq_of_subset_of_card_le h
      (by rw [(size D.rows s).2.2.1,(size D.rows (D.row i)).2.2.1])
    exact a _ ne (eq.symm ▸ D.tag_in D.row i)
  obtain ⟨x,hx,nx⟩ := not_subset.mp sub
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have nr : D.row i ≠ D.row j := (mem_slots.mp hj).symm ▸ ne
  refine ⟨j,?_,nr⟩
  intro r n
  have eq := (show ∀ x y z : Bit, x ≠ y → y ≠ z → z = x by decide) _ _ _ nr n
  rwa [eq]

theorem next_digit (pref : D.Prefix m) (a : D.Only i) (b : D.Only j) :
    D.digit m i = D.digit m j := by
  by_cases d : D.row i = D.row j
  · obtain ⟨l,c,n⟩ := opposite a
    exact (next_pair pref a c n).trans (next_pair pref b c (d ▸ n)).symm
  exact next_pair pref a b d

#print axioms contained
#print axioms next_digit
end Torus.BinaryCases.Board
