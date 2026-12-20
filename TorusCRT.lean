import TorusBase

/-!
# Coprime components of a toric line

The two parameters along a line and both coordinates of its direction can
all be chosen simultaneously by CRT. In particular, a slice with constant
first coordinate in the second component gives a cap in the first component.
-/

namespace Torus

private theorem crtInt {m n : ℕ} (h : m.Coprime n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  obtain ⟨t, ht⟩ := Int.mod_coprime h
  refine ⟨x + m * (t * (y - x)), by simp, ?_⟩
  rw [← mul_assoc]
  have he : x + 1 * (y - x) = y := by omega
  simpa only [he] using (ht.mul_right (y - x)).add_left x

private theorem crtMerge {m n : ℕ} (h : m.Coprime n) {x y : ℤ}
    (hm : x ≡ y [ZMOD m]) (hn : x ≡ y [ZMOD n]) :
    x ≡ y [ZMOD (m * n : ℕ)] := by
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h)).mp ⟨hm, hn⟩

/-- Choose an integer representative for any pair of local points. -/
theorem glue {r s u v : ℕ} (h : Nat.Coprime (r * s) (u * v)) (A B : Point) :
    ∃ C : Point, C.1 ≡ A.1 [ZMOD r] ∧ C.2 ≡ A.2 [ZMOD s] ∧
      C.1 ≡ B.1 [ZMOD u] ∧ C.2 ≡ B.2 [ZMOD v] := by
  obtain ⟨x, hx, hx'⟩ := crtInt (h.of_dvd (dvd_mul_right r s) (dvd_mul_right u v)) A.1 B.1
  obtain ⟨y, hy, hy'⟩ := crtInt (h.of_dvd (dvd_mul_left s r) (dvd_mul_left v u)) A.2 B.2
  exact ⟨(x, y), hx, hy, hx', hy'⟩

/-- A triple lies on a line exactly when it does in each coprime component. -/
theorem split {r s u v : ℕ} (h : Nat.Coprime (r * s) (u * v)) (A B C : Point) :
    Line (r * u) (s * v) A B C ↔ Line r s A B C ∧ Line u v A B C := by
  constructor
  · rintro ⟨i, j, x, y, h₁, h₂, h₃, h₄⟩
    rw [Nat.cast_mul] at h₁ h₂ h₃ h₄
    exact ⟨⟨i, j, x, y, h₁.of_mul_right _, h₂.of_mul_right _, h₃.of_mul_right _,
      h₄.of_mul_right _⟩, ⟨i, j, x, y, h₁.of_mul_left _, h₂.of_mul_left _,
      h₃.of_mul_left _, h₄.of_mul_left _⟩⟩
  · rintro ⟨⟨i, j, x, y, h₁, h₂, h₃, h₄⟩, ⟨i', j', x', y', g₁, g₂, g₃, g₄⟩⟩
    obtain ⟨I, hi, hi'⟩ := crtInt h i i'
    obtain ⟨J, hj, hj'⟩ := crtInt h j j'
    obtain ⟨P, hx, hy, hx', hy'⟩ := glue h (x, y) (x', y')
    rw [Nat.cast_mul] at hi hi' hj hj'
    have hru := h.of_dvd (dvd_mul_right r s) (dvd_mul_right u v)
    have hsv := h.of_dvd (dvd_mul_left s r) (dvd_mul_left v u)
    refine ⟨I, J, P.1, P.2, ?_, ?_, ?_, ?_⟩
    · exact crtMerge hru (h₁.trans ((hi.of_mul_right _).mul hx).symm)
        (g₁.trans ((hi'.of_mul_right _).mul hx').symm)
    · exact crtMerge hsv (h₂.trans ((hi.of_mul_left _).mul hy).symm)
        (g₂.trans ((hi'.of_mul_left _).mul hy').symm)
    · exact crtMerge hru (h₃.trans ((hj.of_mul_right _).mul hx).symm)
        (g₃.trans ((hj'.of_mul_right _).mul hx').symm)
    · exact crtMerge hsv (h₄.trans ((hj.of_mul_left _).mul hy).symm)
        (g₄.trans ((hj'.of_mul_left _).mul hy').symm)

private theorem vertical {u v : ℕ} {A B C : Point}
    (hB : B.1 ≡ A.1 [ZMOD u]) (hC : C.1 ≡ A.1 [ZMOD u]) :
    Line u v A B C := by
  refine ⟨B.2 - A.2, C.2 - A.2, 0, 1, ?_, ?_, ?_, ?_⟩
  · simpa using hB.sub_right A.1
  · simp
  · simpa using hC.sub_right A.1
  · simp

/-- Collinearity is independent of the integer representatives. -/
theorem line_congr {r s : ℕ} {A B C A' B' C' : Point}
    (ha : A.1 ≡ A'.1 [ZMOD r]) (ha' : A.2 ≡ A'.2 [ZMOD s])
    (hb : B.1 ≡ B'.1 [ZMOD r]) (hb' : B.2 ≡ B'.2 [ZMOD s])
    (hc : C.1 ≡ C'.1 [ZMOD r]) (hc' : C.2 ≡ C'.2 [ZMOD s])
    (h : Line r s A B C) : Line r s A' B' C' := by
  obtain ⟨i, j, x, y, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨i, j, x, y, (hb.sub ha).symm.trans h₁, (hb'.sub ha').symm.trans h₂,
    (hc.sub ha).symm.trans h₃, (hc'.sub ha').symm.trans h₄⟩

/-- In each of the u slices, a triple would be vertical locally. Thus each
slice is a cap on the other component, and has at most τ(r,s) labels. -/
theorem upper {r s u v k : ℕ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (_hv : 0 < v)
    (h : Nat.Coprime (r * s) (u * v)) (hk : HasCap (r * u) (s * v) k) :
    ∃ t, HasCap r s t ∧ k ≤ u * t := by
  classical
  obtain ⟨f, hf⟩ := hk
  refine ⟨tau r s, tau_spec hr hs, ?_⟩
  let _ : NeZero u := ⟨hu.ne'⟩
  let row : Fin k → ZMod u := fun i => (f i).1
  let fiber (a : ZMod u) := {i : Fin k // row i = a}
  have bound (a : ZMod u) : Fintype.card (fiber a) ≤ tau r s := by
    let e := (Fintype.equivFin (fiber a)).symm
    let g (i : Fin (Fintype.card (fiber a))) := (e i).val
    have inj : Function.Injective g := fun _ _ he => e.injective (Subtype.ext he)
    have same (i j) : (f (g i)).1 ≡ (f (g j)).1 [ZMOD u] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp ((e i).property.trans (e j).property.symm)
    apply le_tau hr
    refine ⟨fun i => f (g i), ?_⟩
    intro i j l hij hil hjl hl
    apply hf _ _ _ (inj.ne hij) (inj.ne hil) (inj.ne hjl)
    exact (split h _ _ _).mpr ⟨hl, vertical (same j i) (same l i)⟩
  let idx (a : ZMod u) : fiber a ↪ Fin (tau r s) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using bound a))
  let enc : (Σ a, fiber a) ↪ (Σ _ : ZMod u, Fin (tau r s)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl _) idx
  let e := (Equiv.sigmaFiberEquiv row).symm.toEmbedding.trans
    (enc.trans (Equiv.sigmaEquivProd _ _).toEmbedding)
  simpa using Fintype.card_le_of_embedding e

/-- A factor coprime to both original moduli is a cyclic component. -/
theorem strip (m n x : ℕ) (hm : 0 < m) (hn : 0 < n) (hx : 0 < x)
    (h : Nat.Coprime (m * n) x) : tau m (n * x) = tau m n := by
  have hc : Nat.Coprime (m * n) (1 * x) := by simpa using h
  apply le_antisymm
  · have hk : HasCap (m * 1) (n * x) (tau m (n * x)) := by
      simpa using tau_spec hm (Nat.mul_pos hn hx)
    obtain ⟨t, ht, hle⟩ := upper hm hn Nat.one_pos hx hc hk
    exact le_trans (by simpa using hle : tau m (n * x) ≤ t) (le_tau hm ht)
  · obtain ⟨f, hf⟩ := tau_spec hm hn
    apply le_tau hm
    refine ⟨f, ?_⟩
    intro i j k hij hik hjk hl
    apply hf _ _ _ hij hik hjk
    exact ((split hc _ _ _).mp (by simpa using hl)).1

end Torus
