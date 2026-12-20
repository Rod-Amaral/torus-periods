import TorusShear

/-! Each digit at which the first coordinate can change forces
at least φ(p^a) distinct directions through a fixed point. -/
namespace Torus.Shear

variable {p a n j : ℕ}

theorem count_dvd (hp : p.Prime) (hj : j ≤ a) :
    (Finset.univ.filter fun i : Fin (p^a) => (p:ℤ)^j ∣ (i.val:ℤ)).card = p^(a-j) := by
  have eq (i : Fin (p^a)) : (p:ℤ)^j ∣ (i.val:ℤ) ↔
      0 ≡ (i.val:ℤ) * ↑(p^(a-j):ℕ) [ZMOD (p^a:ℕ)] := by
    rw [Int.modEq_iff_dvd, sub_zero, Nat.cast_pow, Nat.cast_pow]
    have e : (p:ℤ)^a = (p:ℤ)^j * (p:ℤ)^(a-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
    rw [e,Int.mul_dvd_mul_iff_right (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))]
  rw [Finset.card_filter]
  simp_rw [eq]
  rw [← hits, hits_eq (Nat.pow_pos hp.pos)]
  simp only [Int.gcd_natCast_natCast,Nat.gcd_eq_left (pow_dvd_pow p (Nat.sub_le a j)),dvd_zero,↓reduceIte]

-- The first coordinate has order j. The second agrees for at least one more digit.
def close (p j : ℕ) (x y : ℤ) : Prop :=
  (p:ℤ)^j ∣ x ∧ (¬ (p:ℤ)^(j+1) ∣ x) ∧ (p:ℤ)^(j+1) ∣ y

instance (p j : ℕ) (x y : ℤ) : Decidable (close p j x y) := by unfold close; infer_instance

abbrev Ix (p a : ℕ) := Fin (2*p^a)

def selected (p a j : ℕ) (f : Ix p a → Point) (u : Ix p a) : Finset (Ix p a) :=
  Finset.univ.filter fun i => close p j ((f i).1-(f u).1) ((f i).2-(f u).2)

def units (p a : ℕ) : Finset (Fin (p^a)) :=
  Finset.univ.filter fun i => ¬(p:ℤ) ∣ (i.val:ℤ)

def nonunits (p a : ℕ) : Finset (Fin (p^a)) :=
  Finset.univ.filter fun i => (p:ℤ) ∣ (i.val:ℤ)

theorem sizes (hp : p.Prime) (ha : 0 < a) :
    (units p a).card = p^a-p^(a-1) ∧ (nonunits p a).card = p^(a-1) := by
  have h : (nonunits p a).card = p^(a-1) := by
    simpa [nonunits] using count_dvd hp (show 1 ≤ a from ha)
  have he : (nonunits p a).card + (units p a).card = p^a := by
    unfold units nonunits
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ,Fintype.card_fin]
  exact ⟨by omega,h⟩

private theorem residue_count (hp : p.Prime) (hj : j < a) :
    (Finset.univ.filter fun i : Fin (p^a) =>
      (p:ℤ)^j ∣ (i.val:ℤ) ∧ ¬ (p:ℤ)^(j+1) ∣ (i.val:ℤ)).card =
    p^(a-j) - p^(a-(j+1)) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin (p^a) => (p:ℤ)^j ∣ (i.val:ℤ))
    (fun i => (p:ℤ)^(j+1) ∣ (i.val:ℤ))
  rw [Finset.filter_filter,Finset.filter_filter, count_dvd hp hj.le] at h
  have e (i : Fin (p^a)) : ((p:ℤ)^j ∣ (i.val:ℤ) ∧ (p:ℤ)^(j+1) ∣ (i.val:ℤ)) ↔
      (p:ℤ)^(j+1) ∣ (i.val:ℤ) := ⟨And.right,fun hd =>
    ⟨(pow_dvd_pow _ (Nat.le_succ j)).trans hd,hd⟩⟩
  simp_rw [e] at h
  rw [count_dvd hp hj] at h
  exact Nat.eq_sub_of_add_eq' h

theorem layer_bound (hp : p.Prime) {f : Ix p a → Point} (cap : Cap (p^a) n f)
    (u : Ix p a) (hj : j < a) :
    p^a-p^(a-1) ≤ (selected p a j f u).card * p^j := by
  let D := Nat.pow_pos hp.pos (n:=a)
  have bound : p^(a-j) - p^(a-(j+1)) ≤ (selected p a j f u).card := by
    rw [← residue_count hp hj]
    apply Finset.card_le_card_of_surjOn fun i => Relations.red D ((f i).1-(f u).1)
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := (Finset.mem_filter.mp hz).2
    have div : (p:ℤ)^j ∣ (f u).1 - ((f u).1 + (z.val:ℤ)) := by simpa using hz₁
    obtain ⟨i,hi,hy⟩ := match_row hp cap u _ hj div
    have e : (z.val:ℤ) ≡ (f i).1-(f u).1 [ZMOD (p^a:ℕ)] := by
      rw [Int.modEq_iff_dvd, Nat.cast_pow,sub_sub]
      exact hi
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,hy⟩, ?_⟩
    · exact (e.of_dvd (by rw [Nat.cast_pow]; exact pow_dvd_pow _ hj.le)).dvd_iff.mp hz₁
    · exact fun h => hz₂ ((e.of_dvd (by rw [Nat.cast_pow]; exact pow_dvd_pow _ hj)).dvd_iff.mpr h)
    · apply Fin.ext
      exact (Int.natCast_modEq_iff.mp ((Relations.red_eq D _).trans e.symm)).eq_of_lt_of_lt
        (Fin.isLt _) z.isLt
  have h := Nat.mul_le_mul_right (p^j) bound
  rw [Nat.sub_mul,Nat.pow_sub_mul_pow _ hj.le,show a-(j+1) = a-1-j by omega,
    Nat.pow_sub_mul_pow _ (show j ≤ a-1 by omega)] at h
  exact h

end Torus.Shear
