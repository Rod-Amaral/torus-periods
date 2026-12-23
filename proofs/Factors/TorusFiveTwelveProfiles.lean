import TorusFiveTwelveGraphs

/-! The only finite check uses graphs on four positions. -/
namespace Torus.Twelve
abbrev Form := H × H
abbrev val (u : Form) (x : H) := shape u.1 u.2 x
abbrev hit (u l : Form) (x : H) := val u x = l.1*x+l.2
abbrev crosses (u l : Form) := ∃ x : H, hit u l x
abbrev through (u v w : Form) := ∀ x y : H, x ≠ y →
  ∃ l : Form, hit u l x ∧ hit u l y ∧ (crosses v l ∨ crosses w l)
abbrev common (u v w : Form) := ∃ l : Form, crosses u l ∧ crosses v l ∧ crosses w l

theorem hit_shift (u l c : Form) (x : H) : hit (u-c) (l-c) x ↔ hit u l x := by
  change (u.1-c.1)*x+(u.2-c.2)+quad x = (l.1-c.1)*x+(l.2-c.2) ↔
    u.1*x+u.2+quad x = l.1*x+l.2
  constructor <;> intro h <;> linear_combination h

theorem crosses_shift (u l c : Form) : crosses (u-c) (l-c) ↔ crosses u l :=
  exists_congr fun x => hit_shift u l c x

theorem through_shift (u v w c : Form) (h : through (u-c) (v-c) (w-c)) : through u v w := by
  intro x y ne
  obtain ⟨l,hx,hy,hz⟩ := h x y ne
  have eq : l = (l+c)-c := (add_sub_cancel_right _ _).symm
  rw [eq,hit_shift] at hx hy
  rw [eq,crosses_shift,crosses_shift] at hz
  exact ⟨_,hx,hy,hz⟩

theorem common_shift (u v w c : Form) (h : common (u-c) (v-c) (w-c)) : common u v w := by
  obtain ⟨l,hu,hv,hw⟩ := h
  have eq : l = (l+c)-c := (add_sub_cancel_right _ _).symm
  rw [eq,crosses_shift] at hu hv hw
  exact ⟨_,hu,hv,hw⟩

theorem pair_if_cross (u l : Form) (h : crosses u l) :
    ∃ x y : H, x ≠ y ∧ hit u l x ∧ hit u l y := by
  have base : ∀ l : Form, crosses 0 l → ∃ x y : H, x ≠ y ∧ hit 0 l x ∧ hit 0 l y :=
    by decide +kernel
  have nz := (crosses_shift u l u).mpr h
  rw [sub_self] at nz
  obtain ⟨x,y,ne,hx,hy⟩ := base _ nz
  have hh (t) (e : hit 0 (l-u) t) := (hit_shift u l u t).mp (by rwa [sub_self])
  exact ⟨x,y,ne,hh x hx,hh y hy⟩

theorem reach (u : Form) (x y : H) : ∃ l : Form, crosses u l ∧ y = l.1*x+l.2 := by
  have base : ∀ x y : H, ∃ l : Form, crosses 0 l ∧ y = l.1*x+l.2 := by decide +kernel
  obtain ⟨l,hl,e⟩ := base x (y-(u.1*x+u.2))
  refine ⟨l+u,(crosses_shift u (l+u) u).mp ?_,?_⟩
  · rwa [sub_self,add_sub_cancel_right]
  change y = (l.1+u.1)*x+(l.2+u.2)
  linear_combination e

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 600000 in
set_option synthInstance.maxSize 4096 in
theorem finite : ∀ v w : Form, common 0 v w ∨ through 0 v w ∨ through v 0 w ∨ through w 0 v :=
  by
    unfold common through crosses hit
    decide +kernel

theorem alternatives (u v w : Form) :
    common u v w ∨ through u v w ∨ through v u w ∨ through w u v := by
  have h := finite (v-u) (w-u)
  rw [← sub_self u] at h
  exact h.imp (common_shift _ _ _ u)
    (Or.imp (through_shift _ _ _ u) (Or.imp (through_shift _ _ _ u) (through_shift _ _ _ u)))

#print axioms alternatives
#print axioms reach
end Torus.Twelve
