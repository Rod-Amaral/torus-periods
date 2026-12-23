import TorusFiveIndependent
namespace Torus.Shear
open Finset
variable {m n : ℕ}

theorem residue_samples (hm : 1 < m) (f : Fin (2*m) → Point) (cap : Cap m n f)
    (a : Fin (2*m)) :
    ∃ r : Fin m.minFac → Fin (2*m), (∀ i, (m:ℤ) ∣ (f (r i)).2-(f a).2) ∧
      ∀ i j, i ≠ j → ¬(m:ℤ) ∣ (f (r i)).1-(f (r j)).1 := by
  have pos : 0 < count m f (f a).1 (f a).2 := (positive _ _ _).mpr ⟨a,by simp⟩
  have choice (i : Fin m.minFac) : ∃ t : Finset ℕ, ∃ r : Fin (2*m),
      t ⊆ m.primeFactors ∧ t.Nonempty ∧
      (m:ℤ) ∣ (f r).1-((f a).1+displacement m t i.val) ∧
      (m:ℤ) ∣ (f r).2-(f a).2 := by
    obtain ⟨t,ht,tn,pt⟩ := grid_escape hm f cap _ _ pos (fun _ => (i.val:ℤ))
    obtain ⟨r,hx,hy⟩ := (positive _ _ _).mp pt
    exact ⟨t,r,ht,tn,hx,hy⟩
  choose t r valid using choice
  have diff (i j : Fin m.minFac) (lt : j < i) : ¬(m:ℤ) ∣ (f (r i)).1-(f (r j)).1 := by
    intro hd
    apply separate (valid i).1 (valid j).1 (valid i).2.1 (Fin.lt_def.mp lt) i.isLt
    have d := dvd_sub hd (dvd_sub (valid i).2.2.1 (valid j).2.2.1)
    convert d using 1
    ring
  refine ⟨r,fun i => (valid i).2.2.2,fun i j ne => ?_⟩
  rcases lt_or_gt_of_ne ne with h|h
  · intro hd
    exact diff j i h (by simpa only [neg_sub] using dvd_neg.mpr hd)
  exact diff i j h

theorem residue_size (hm : 1 < m) (f : Fin (2*m) → Point) (cap : Cap m n f)
    (a : Fin (2*m)) :
    m.minFac ≤ #(univ.filter fun i => (m:ℤ) ∣ (f i).2-(f a).2) := by
  obtain ⟨r,hy,hx⟩ := residue_samples hm f cap a
  rw [← Fintype.card_fin m.minFac,← card_univ]
  refine card_le_card_of_injOn r (fun i _ => mem_filter.mpr ⟨mem_univ _,hy i⟩) ?_
  intro i _ j _ eq
  by_contra ne
  exact hx i j ne (by rw [eq,sub_self]; exact dvd_zero _)

#print axioms residue_samples
#print axioms residue_size
end Torus.Shear
