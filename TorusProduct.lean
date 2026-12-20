import TorusCRT

/-!
# Combining a cap and a labelled configuration

Replace each label of the original cap by a group of new points. The
prime-power construction forces every collinear triple of new points to
come from three distinct original labels. Projecting such a triple onto
the original torus then contradicts the cap property.
-/

namespace Torus

theorem product
    (localCap : ∀ (p a b D t : ℕ), Nat.Prime p → 0 < a → t ≤ p^D →
      D + cost p a ≤ b →
      ∃ f : Fin t × Fin (p^a) → Point, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        Line (p^a) (p^b) (f i) (f j) (f k) →
        i.1 ≠ j.1 ∧ i.1 ≠ k.1 ∧ j.1 ≠ k.1)
    (r s p a b D : ℕ) (hp : Nat.Prime p) (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : Nat.Coprime (r * s) p) (ht : tau r s ≤ p^D) (hb : D + cost p a ≤ b) :
    tau (r * p^a) (s * p^b) = p^a * tau r s := by
  have hc := (h.pow_right a).mul_right (h.pow_right b)
  have hm := Nat.mul_pos hr (Nat.pow_pos hp.pos (n := a))
  have hn := Nat.mul_pos hs (Nat.pow_pos hp.pos (n := b))
  apply le_antisymm
  · obtain ⟨t, hcap, hle⟩ :=
      upper hr hs (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) hc (tau_spec hm hn)
    exact hle.trans (Nat.mul_le_mul_left _ (le_tau hr hcap))
  · obtain ⟨g, hg⟩ := tau_spec hr hs
    obtain ⟨f, hf⟩ := localCap p a b D (tau r s) hp ha ht hb
    let e := (Fintype.equivFinOfCardEq (α := Fin (tau r s) × Fin (p^a))
      (n := p^a * tau r s) (by simp [Nat.mul_comm])).symm
    have lift (i : Fin (p^a * tau r s)) := glue hc (g (e i).1) (f (e i))
    let F (i) := Classical.choose (lift i)
    apply le_tau hm
    refine ⟨F, ?_⟩
    intro i j k hij hik hjk hl
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := Classical.choose_spec (lift i)
    obtain ⟨hj₁, hj₂, hj₃, hj₄⟩ := Classical.choose_spec (lift j)
    obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := Classical.choose_spec (lift k)
    obtain ⟨h₁, h₂⟩ := (split hc _ _ _).mp hl
    obtain ⟨hij', hik', hjk'⟩ :=
      hf _ _ _ (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
        (line_congr hi₃ hi₄ hj₃ hj₄ hk₃ hk₄ h₂)
    exact hg _ _ _ hij' hik' hjk' (line_congr hi₁ hi₂ hj₁ hj₂ hk₁ hk₂ h₁)

end Torus
