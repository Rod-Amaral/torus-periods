import TorusFiveRowFactor
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

@[simp] theorem regular_iff : x∈regular f ↔ rowSize f x≤2 := by simp [regular]

theorem Oblique.tangents (h : Oblique f) :
    ∃ t : F→F, ∀ x∈regular f, absent f x={t x} := by
  have pick (x : F) : ∃ t : F, x∈regular f → absent f x={t} := by
    by_cases v : x∈regular f
    · have eq : (absent f x).card=1 := by
        rw [h.missing_size,defects,Nat.sub_eq_zero_of_le (regular_iff.mp v)]
      obtain ⟨t,ht⟩ := card_eq_one.mp eq
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun y => (v y).elim⟩
  choose t ht using pick
  exact ⟨t,ht⟩

theorem Oblique.reciprocal (h : Oblique f) (hy : y∈regular f)
    {t : F} (one : absent f y={t}) (ne : x≠y)
    (ok : defects f x=0 ∨ slope f x y≠0) :
    factors f x (slope f x y) = (t-slope f x y)*(slope f x y)^defects f x := by
  have e := h.identity ne.symm (Or.inl (Nat.sub_eq_zero_of_le (regular_iff.mp hy)))
  rw [symmetry f x y,weight_flip f ne,factors,one,prod_singleton,defects,
    Nat.sub_eq_zero_of_le (regular_iff.mp hy),pow_zero,mul_neg,neg_inj] at e
  have nz : weight f x y≠0 := by
    intro w
    rw [w,mul_zero] at e
    exact zero_ne_one e
  apply mul_right_cancel₀ nz
  rw [h.identity ne ok,mul_right_comm (t-_),←neg_sub (slope f x y),neg_mul,e,neg_one_mul]

theorem Oblique.chords (h : Oblique f) {t : F→F}
    (ht : ∀ i∈regular f, absent f i={t i}) (hx : x∈regular f) (hy : y∈regular f) :
    2*(f y-f x)=(t x+t y)*(y-x) := by
  by_cases ne : x=y
  · rw [ne];ring
  have e := h.reciprocal hy (ht _ hy) ne (Or.inl (Nat.sub_eq_zero_of_le (regular_iff.mp hx)))
  rw [factors,ht _ hx,prod_singleton,defects,Nat.sub_eq_zero_of_le (regular_iff.mp hx),
    pow_zero,mul_one] at e
  linear_combination (y-x)*e - 2*line_eq f ne

theorem two_ne (odd : 2<p) : (2:F)≠0 := by
  have nd : ¬p∣2 := fun d => Nat.not_le_of_lt odd (Nat.le_of_dvd (by decide) d)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd

theorem Oblique.singleton (h : Oblique f) (odd : 2<p)
    (sx : rowSize f x=1) (sy : rowSize f y=1) : x=y := by
  obtain ⟨t,ht⟩ := h.tangents
  have tag (a) (ha : rowSize f a=1) : a∈regular f ∧ t a=0 := by
    have mem : a∈regular f := regular_iff.mpr (ha.le.trans (by decide))
    have z := (h.zero_absent a).mpr ha
    rw [ht _ mem,mem_singleton] at z
    exact ⟨mem,z.symm⟩
  have e := h.chords ht (tag x sx).1 (tag y sy).1
  rw [(tag x sx).2,(tag y sy).2,zero_add,zero_mul] at e
  have same := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (two_ne odd))
  exact card_le_one.mp sx.le _ (show x∈Square.part f x by simp) _
    (Square.mem_part.mpr same)

#print axioms Oblique.singleton
end Torus.RowGraph
