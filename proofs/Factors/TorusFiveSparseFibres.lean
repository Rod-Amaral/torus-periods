import TorusFiveLowRows
namespace Torus.Shear
open Finset
variable {m n r h : ℕ}

def coarse_x (m r : ℕ) (f : Fin (2*m) → Point) (y : ℤ) : Finset ℤ :=
  (univ.filter fun i => (m:ℤ) ∣ (f i).2-y).image fun i => (f i).1 % stride m r

theorem uniform_if_small (hm : 1 < m) (f : Fin (2*m) → Point) (cap : Cap m n f)
    (rd : r ∣ m) (rp : r.Prime) (lower : ∀ p ∈ m.primeFactors.erase r, h ≤ p)
    (x y v : ℤ) (hv : stride m r ∣ v) (small : #(coarse_x m r f y) < h) :
    count m f x y = count m f (x+v) y := by
  by_contra ne
  have dm : stride m r ∣ (m:ℤ) := by
    refine ⟨r,?_⟩
    rw [stride,← Nat.cast_mul,Nat.div_mul_cancel rd]
  have choice (i : Fin h) : ∃ t : Finset ℕ, t ⊆ m.primeFactors.erase r ∧ t.Nonempty ∧
      (x+displacement m t i.val)%stride m r ∈ coarse_x m r f y := by
    obtain ⟨t,ht,tn,he⟩ := difference_escape hm f cap x y v hv ne i.val
    let a := x+displacement m t i.val
    have e : 0 < count m f a y ∨ 0 < count m f (a+v) y := by
      change count m f a y ≠ count m f (a+v) y at he
      omega
    refine ⟨t,ht,tn,?_⟩
    rcases e with hh|hh
    · obtain ⟨b,hb,hy⟩ := (positive _ _ _).mp hh
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hy⟩,
        (Int.modEq_iff_dvd.mpr (dm.trans hb)).symm⟩
    obtain ⟨b,hb,hy⟩ := (positive _ _ _).mp hh
    have d : stride m r ∣ (f b).1-a := by
      simpa only [sub_add_eq_sub_sub,sub_add_cancel] using dvd_add (dm.trans hb) hv
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hy⟩,(Int.modEq_iff_dvd.mpr d).symm⟩
  choose t valid using choice
  let c (i : Fin h) := (x+displacement m (t i) i.val)%stride m r
  have diff (i j : Fin h) (lt : j < i) (eq : c j = c i) : False := by
    have d := Int.modEq_iff_dvd.mp (show
        x+displacement m (t j) j.val ≡ x+displacement m (t i) i.val [ZMOD stride m r] from eq)
    rw [add_sub_add_left_eq_sub] at d
    exact separate_low (valid i).1 (valid j).1 rd rp (valid i).2.1 (Fin.lt_def.mp lt)
      (fun p hp => i.isLt.trans_le (lower p hp)) d
  apply Nat.not_le.mpr small
  rw [← Fintype.card_fin h,← card_univ]
  refine card_le_card_of_injOn c (fun i _ => (valid i).2.2) ?_
  intro i _ j _ eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with a|a
  · exact diff j i a eq
  exact diff i j a eq.symm

#print axioms uniform_if_small
end Torus.Shear
