import TorusFiveDigitTogether

/-! Removing points common to the two row images. -/
namespace Torus.BinaryCases.Board
open Finset Tall Average
variable {p k : ℕ} (D : Board p k)

def shelf (s : Bit) := D.oval D.row s
theorem contains (i) : D.tag i ∈ D.shelf (D.row i) := D.tag_in D.row i
theorem arc (s) : Arc (D.shelf s) := (size D.rows s).2.1
theorem card (s) : (D.shelf s).card = p+1 := (size D.rows s).2.2.1

open Classical in
noncomputable def free : Finset (Slot p) := univ.filter D.Only

def Common (m : ℤ) := ∀ i ∈ D.free, ∀ j ∈ D.free, (D.f i).2 ≡ (D.f j).2 [ZMOD m]

variable {D} {r s : Bit} {i j : Slot p} {m : ℤ}

theorem mem_free : i ∈ D.free ↔ D.Only i := by
  classical
  simp [free]

theorem only_if (e : D.row i = r) (rs : r ≠ s) (h : D.tag i ∉ D.shelf s) : i ∈ D.free := by
  apply mem_free.mpr
  intro t ne
  rw [e] at ne
  have eq := (show ∀ x y z : Bit, x ≠ y → x ≠ z → z = y by decide) _ _ _ rs ne
  rw [eq]
  exact h

theorem private_count (D : Board p k) (rs : r ≠ s) :
    p+1 ≤ (part D.free D.row r).card + (D.shelf r ∩ D.shelf s).card := by
  have h : D.shelf r ⊆ (part D.free D.row r).image D.tag ∪ (D.shelf r ∩ D.shelf s) := by
    intro x hx
    by_cases g : x ∈ D.shelf s
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,g⟩)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have e := mem_slots.mp hu
    exact mem_union_left _ (mem_image.mpr ⟨u,mem_part.mpr ⟨only_if e rs g,e⟩,rfl⟩)
  exact (D.card r).symm.le.trans ((card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _)))

theorem private_total (D : Board p k) :
    (part D.free D.row 0).card + (part D.free D.row 1).card = D.free.card := by
  have h := total D.free D.row
  rw [show (univ : Finset Bit) = {0,1} by decide,sum_insert (by decide),sum_singleton] at h
  exact h

theorem private_arcs (base : D.Common m) (c e : Bit) :
    let S := part D.free (turn D.row (D.digit m) c) e
    S.card ≤ p+1 ∧ (3 ≤ S.card → Arc (S.image D.tag) ∧ (S.image D.tag).card = S.card) :=
  slice_arc Nat.prime_two D.hp D.ho (plane p D.hp D.ho).le D.f D.cap _
    (tilt D.f D.free m base c e)

theorem private_most (h : D.shelf 0 ≠ D.shelf 1) : p+1 < D.free.card := by
  have ns : ¬ D.shelf 1 ⊆ D.shelf 0 :=
    fun e => h (eq_of_subset_of_card_le e (by rw [D.card,D.card])).symm
  have upper := overlap D.hp D.ho _ _ (D.arc 0) (D.arc 1) (D.card 0) (D.card 1).le
    (by rw [D.card];have := D.large;omega) ns
  rw [D.card] at upper
  have h₀ := D.private_count (by decide : (0:Bit) ≠ 1)
  have h₁ := D.private_count (by decide : (1:Bit) ≠ 0)
  rw [inter_comm] at h₁
  have := D.private_total
  have := D.large
  omega

theorem one_common (big : 17 ≤ p) (base : D.Common m)
    (small : (D.shelf 0 ∩ D.shelf 1).card ≤ 1) :
    ∀ i ∈ D.free, ∀ j ∈ D.free, D.digit m i = D.digit m j := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have count (r : Bit) : p+1 ≤ (part D.free D.row r).card + 1 := by
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) r with rfl|rfl
    · exact (D.private_count (by decide : (0:Bit) ≠ 1)).trans (Nat.add_le_add_left small _)
    rw [inter_comm] at small
    exact (D.private_count (by decide : (1:Bit) ≠ 0)).trans (Nat.add_le_add_left small _)
  apply Linear.digit (L:=1) (by omega) (overlap D.hp D.ho) D.shelf D.arc D.card
    D.free D.tag D.row (D.digit m) _ _ count (private_arcs base)
  · intro i hi
    obtain ⟨s,ns⟩ := (show ∀ a : Bit, ∃ b, a ≠ b by decide) (D.row i)
    exact ⟨D.contains _,s,mem_free.mp hi s ns⟩
  intro u r ne
  have eu : u ≠ r := fun e => ne (congrArg D.shelf e)
  rw [filter_true_of_mem]
  · exact count u
  intro i hi
  exact mem_free.mp (mem_part.mp hi).1 r ((mem_part.mp hi).2.symm ▸ eu)

#print axioms private_most
#print axioms one_common
end Torus.BinaryCases.Board
