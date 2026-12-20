import TorusFiveTranslate

/-! A distinguished entry in each two-element row forbids inclined triples through it.
    The two colors must be independent of the row. -/
namespace Torus.Five
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def Entry (f g : K → K) (i a : K) := a = f i ∨ a = g i

def Separated (f g : K → K) : Prop :=
  ∀ (i j k s : K), j ≠ i → k ≠ i → s ≠ 0 →
    Entry f g j (f i + s*(j-i)) → Entry f g k (f i + s*(k-i)) → j = k

variable {f g : K → K}

theorem shared (two : ∀ i, f i ≠ g i) (h : Separated f g) (i j : K) :
    Entry f g j (f i) := by
  by_cases e : j = i
  · exact Or.inl (congrArg f e.symm)
  by_contra no
  let c (k : K) := if f k = f i then g k else f k
  let t (k : K) := (c k - f i)/(k-i)
  have hc (k : K) : Entry f g k (c k) ∧ c k ≠ f i := by
    unfold c Entry
    split
    · rename_i u
      exact ⟨Or.inr rfl,fun v => two k (u.trans v.symm)⟩
    · exact ⟨Or.inl rfl,by assumption⟩
  have ht (k : K) (ne : k ≠ i) : t k ≠ 0 ∧ f i + t k*(k-i) = c k := by
    refine ⟨div_ne_zero (sub_ne_zero.mpr (hc k).2) (sub_ne_zero.mpr ne),?_⟩
    unfold t
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
    ring
  have ti : t i = 0 := by simp [t]
  have inj : Function.Injective t := by
    intro x y he
    by_cases ex : x = i
    · by_contra n
      exact (ht y (by grind)).1 (he.symm.trans (ex ▸ ti))
    by_cases ey : y = i
    · exact ((ht x ex).1 (he.trans (ey ▸ ti))).elim
    apply h i x y (t x) ex ey (ht x ex).1
    · rw [(ht x ex).2]
      exact (hc x).1
    rw [he,(ht y ey).2]
    exact (hc y).1
  let s := (g j - f i)/(j-i)
  have nz : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (fun z => no (Or.inr z.symm))) (sub_ne_zero.mpr e)
  have gj : f i + s*(j-i) = g j := by
    unfold s
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr e)]
    ring
  obtain ⟨k,hk⟩ := Finite.injective_iff_surjective.mp inj s
  have nk : k ≠ i := fun z => nz (hk.symm.trans (z ▸ ti))
  have eq : k = j := by
    apply h i k j s nk e nz
    · rw [← hk,(ht k nk).2]
      exact (hc k).1
    rw [gj]
    exact Or.inr rfl
  subst k
  have : g j = c j := gj.symm.trans (by rw [← hk]; exact (ht j e).2)
  rw [show c j = f j from ite_eq_right (fun z => no (Or.inl z.symm))] at this
  exact two j this.symm

theorem support (two : ∀ i, f i ≠ g i) (h : Separated f g) (i j a : K)
    (mem : Entry f g i a) : Entry f g j a := by
  rcases mem with rfl|rfl
  · exact shared two h i j
  by_cases c : ∀ x, f x = f i
  · by_cases eq : g i = g j
    · exact Or.inr eq
    have ne : i ≠ j := fun z => eq (congrArg g z)
    let s := (g i - g j)/(i-j)
    have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr eq) (sub_ne_zero.mpr ne)
    let k := i - (g i - f i)/s
    have ik : f k + s*(i-k) = g i := by
      rw [c k]
      unfold k
      rw [sub_sub_cancel,mul_div_cancel₀ _ sn]
      ring
    have jk : f k + s*(j-k) = g j := by
      have es : s*(i-j) = g i-g j := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
      linear_combination ik - es
    have ni : i ≠ k := by
      intro q
      rw [← q,sub_self,mul_zero,add_zero] at ik
      exact two i ik
    have nj : j ≠ k := by
      intro q
      rw [← q,sub_self,mul_zero,add_zero] at jk
      exact two j jk
    exact (ne (h k i j s ni nj sn (Or.inr ik) (Or.inr jk))).elim
  push Not at c
  obtain ⟨k,hk⟩ := c
  rw [← (shared two h k i).resolve_left hk]
  exact shared two h k j

#print axioms support
end Torus.Five
