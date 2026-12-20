import Torus
import TorusLabels
import TorusRows
import TorusPlane

/-!
# The threshold at heights qᵏp

When the plane rows all project to one common set of p+1 labels, choose
one representative of each label in every row. The repeated projection
of each same-label pair forces a local no-third-point condition. This
is precisely the hypothesis of the label bound.
-/
namespace Torus

private theorem transition_lower {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (lt : q < p) {ι : Type} (f : ι → Point) (cap : Cap (q*p) (q^k*p) f)
    (S : Finset (XY p)) (hc : S.card = p+1)
    (common : ∀ z ∈ S, ∀ x : Fin q, ∃ i, (f i).1 ≡ (x.val:ℤ) [ZMOD q] ∧ xy p (f i) = z) :
    Nat.clog q (p+1) + cost q 1 ≤ k := by
  let e := (Finset.equivFinOfCardEq hc).symm
  have rep (i : Fin (p+1)) (x : Fin q) := common _ (e i).property x
  choose pick row proj using rep
  have inj (i j : Fin (p+1)) (x y : Fin q) (h : pick i x = pick j y) : i = j ∧ x = y := by
    constructor
    · apply e.injective
      apply Subtype.ext
      rw [← proj i x, h, proj j y]
    · have hxy := (row i x).symm
      rw [h] at hxy
      exact Fin.ext ((Int.natCast_modEq_iff.mp (hxy.trans (row j y))).eq_of_lt_of_lt x.isLt y.isLt)
  apply label_bound (k:=k) hq (Nat.succ_pos p) (fun i x => f (pick i x)) row
  intro i j x y z ne diff hl
  have neq (u : Fin q) (hu : i ≠ j ∨ z ≠ u) : pick i u ≠ pick j z := by
    intro he
    obtain ⟨ij,uz⟩ := inj i j u z he
    exact hu.elim (fun h => h ij) (fun h => h uz.symm)
  apply cap _ _ _ (fun h => ne (inj i i x y h).2)
    (neq x (diff.imp_right And.left)) (neq y (diff.imp_right And.right))
  refine (split (split_aux hq hp lt k) _ _ _).mpr ⟨hl,?_⟩
  rw [plane_det hp,proj i x,proj i y]
  simp [det]

private theorem transition_upper {q p k : ℕ} (hq : q.Prime) (hp : p.Prime)
    (lt : q < p) (h : Nat.clog q (p+1) + cost q 1 ≤ k) :
    tau (q*p) (q^k*p) = q*(p+1) := by
  have pe := plane p hp (hq.two_le.trans_lt lt)
  have hc := (Nat.coprime_primes hp hq).mpr lt.ne'
  have eq := factor p p q 1 k (Nat.clog q (p+1)) hq Nat.one_pos hp.pos hp.pos
    (hc.mul_left hc) (by rw [pe]; exact Nat.le_pow_clog hq.one_lt _) h
  rw [pe,pow_one,Nat.mul_comm p q,Nat.mul_comm p (q^k)] at eq
  exact eq

/-- A sharp change in attainability as the exponent of q varies. -/
theorem transition (q p : ℕ) (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p))
    (bound : ∀ A B : Finset (XY p), Arc A → Arc B → A.card = p+1 → B.card ≤ p+1 →
      3 ≤ B.card → ¬ B ⊆ A → (A ∩ B).card ≤ 2*(p+2-B.card)+2)
    (k : ℕ) :
    tau (q*p) (q^k*p) = q*(p+1) ↔ Nat.clog q (p+1) + cost q 1 ≤ k := by
  have lt : q < p := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) q
    omega
  refine ⟨?_, transition_upper hq hp lt⟩
  intro max
  let _ : Fact q.Prime := ⟨hq⟩
  have up := (plane p hp (hq.two_le.trans_lt lt)).le
  have h := tau_spec (Nat.mul_pos hq.pos hp.pos)
    (Nat.mul_pos (Nat.pow_pos hq.pos (n:=k)) hp.pos)
  rw [max] at h
  obtain ⟨f,cap⟩ := h
  let R (i : Fin (q*(p+1))) : ZMod q := (f i).1
  let V (r : ZMod q) := Finset.univ.filter (fun i => R i = r)
  let S (r : ZMod q) := (V r).image (fun i => xy p (f i))
  have loc (r : ZMod q) : ∀ i ∈ V r, ∀ j ∈ V r, ∀ l ∈ V r,
      Line q (q^k) (f i) (f j) (f l) := by
    intro i hi j hj l hl
    have eq (a) (ha : a ∈ V r) : (f a).1 ≡ (f i).1 [ZMOD q] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hi).2.symm)
    refine ⟨(f j).2-(f i).2, (f l).2-(f i).2, 0,1,?_,?_,?_,?_⟩
    · simpa using (eq _ hj).sub_right (f i).1
    · simp
    · simpa using (eq _ hl).sub_right (f i).1
    · simp
  have slice (r : ZMod q) := slice_arc hq hp lt up f cap (V r) (loc r)
  have size (r : ZMod q) : (V r).card = p+1 := by
    have eq : ∑ r : ZMod q, (V r).card = ∑ _ : ZMod q, (p+1) := by
      rw [show ∑ r : ZMod q, (V r).card = q*(p+1) by
        simpa [V] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ R]
      simp
    exact (Finset.sum_eq_sum_iff_of_le (fun t _ => (slice t).1)).mp eq r (Finset.mem_univ _)
  have sizes (r : ZMod q) : Arc (S r) ∧ (S r).card = p+1 := by
    have h' := (slice r).2 (by rw [size]; have := hp.two_le; omega)
    rw [size] at h'
    exact h'
  have same := common_rows hq hp range up bound f cap S (fun _ => rfl)
    (fun r => (sizes r).1) (fun r => (sizes r).2)
  apply transition_lower hq hp lt f cap (S 0) (sizes 0).2
  intro z hz x
  rw [same 0 (x.val:ZMod q)] at hz
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hz
  refine ⟨i,?_,e⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (Finset.mem_filter.mp hi).2

end Torus
