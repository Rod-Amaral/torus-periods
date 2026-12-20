import TorusRepeatInduct

/-! The precise amplification threshold for the plane above a prime power. -/
namespace Torus.Repeat
open Tall
variable {q a p k : ℕ}

private theorem lower_bound (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (co : Nat.Coprime (q^a*q^k) (p*p)) {ι : Type} (f : ι → Point)
    (cap : Cap (q^a*p) (q^k*p) f)
    (S : Finset (XY p)) (hc : S.card = p+1)
    (common : ∀ z ∈ S, ∀ x : Fin (q^a),
       ∃ i, (f i).1 ≡ (x.val:ℤ) [ZMOD (q^a:ℕ)] ∧ xy p (f i) = z) :
    (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1) ≤ k := by
  let e := (Finset.equivFinOfCardEq hc).symm
  have rep (i : Fin (p+1)) (x : Fin (q^a)) := common _ (e i).property x
  choose pick row proj using rep
  have inj (i j : Fin (p+1)) (x y : Fin (q^a)) (h : pick i x = pick j y) : i = j ∧ x = y := by
    constructor
    · apply e.injective
      apply Subtype.ext
      rw [← proj i x, h, proj j y]
    · have hxy := (row i x).symm
      rw [h] at hxy
      exact Fin.ext ((Int.natCast_modEq_iff.mp (hxy.trans (row j y))).eq_of_lt_of_lt x.isLt y.isLt)
  apply (label_capacity hq ha (by have := hp.two_le; omega : 2 ≤ p+1)).mp
  let g (i : Fin (p+1) × Fin (q^a)) := pick i.1 i.2
  have ig : Function.Injective g := fun i j he => Prod.ext (inj _ _ _ _ he).1 (inj _ _ _ _ he).2
  refine ⟨fun i => f (g i),?_⟩
  intro i j l ij il jl line
  have bad : det (e i.1).val (e j.1).val (e l.1).val ≠ 0 := by
    intro he
    apply cap _ _ _ (ig.ne ij) (ig.ne il) (ig.ne jl)
    refine (split co _ _ _).mpr ⟨line,?_⟩
    rw [plane_det hp]
    simp only [g,proj]
    exact he
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> apply bad <;> rw [eq] <;> simp [det]
  ring

private theorem upper_bound (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (lt : q < p)
    (h : (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1) ≤ k) :
    tau (q^a*p) (q^k*p) = q^a*(p+1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let b := (exactFormula (q^a)).factorization q
  have pe := plane p hp (hq.two_le.trans_lt lt)
  have hc := (Nat.coprime_primes hp hq).mpr lt.ne'
  have lo : b+(Nat.clog q (p+1)-1) ≤ k := h
  have full : tau (q^a) (q^b) = 2*q^a := (power_full_iff hq ha).mpr le_rfl
  have eq := Transfer.product p p a b (k-b) ha hp.pos hp.pos
    (hc.mul_left hc) (by rw [pe]; exact (Nat.clog_le_iff_le_pow hq.one_lt).mp (by omega)) full
  rw [Nat.add_sub_of_le (by omega : b ≤ k),pe,Nat.mul_comm p (q^a),Nat.mul_comm p (q^k)] at eq
  exact eq

theorem sharp (hq : q.Prime) (ha : 0 < a) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) (k : ℕ) :
    tau (q^a*p) (q^k*p) = q^a*(p+1) ↔
      (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1) ≤ k := by
  have lt : q < p := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) q
    omega
  have qp := (Nat.coprime_primes hq hp).mpr lt.ne
  have co : Nat.Coprime (q^a*q^k) (p*p) :=
    ((qp.pow_left a).mul_left (qp.pow_left k)).mul_right ((qp.pow_left a).mul_left (qp.pow_left k))
  refine ⟨?_,upper_bound hq ha hp lt⟩
  intro max
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have up := (plane p hp (hq.two_le.trans_lt lt)).le
  have h := tau_spec (Nat.mul_pos (Nat.pow_pos hq.pos (n:=a)) hp.pos)
    (Nat.mul_pos (Nat.pow_pos hq.pos (n:=k)) hp.pos)
  rw [max] at h
  obtain ⟨f,cap⟩ := h
  let R (i : Fin (q^a*(p+1))) : ZMod (q^a) := (f i).1
  let V (r : ZMod (q^a)) := Finset.univ.filter (fun i => R i = r)
  let S (r : ZMod (q^a)) := (V r).image (fun i => xy p (f i))
  have loc (r : ZMod (q^a)) : ∀ i ∈ V r, ∀ j ∈ V r, ∀ l ∈ V r,
      Line (q^a) (q^k) (f i) (f j) (f l) := by
    intro i hi j hj l hl
    have eq (z) (hz : z ∈ V r) : (f z).1 ≡ (f i).1 [ZMOD (q^a:ℕ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp
        ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hi).2.symm)
    refine ⟨(f j).2-(f i).2, (f l).2-(f i).2, 0,1,?_,?_,?_,?_⟩
    · simpa using (eq _ hj).sub_right (f i).1
    · simp
    · simpa using (eq _ hl).sub_right (f i).1
    · simp
  have slice (r : ZMod (q^a)) := plane_slice co hp up f cap (V r) (loc r)
  have size (r : ZMod (q^a)) : (V r).card = p+1 := by
    have eq : ∑ r : ZMod (q^a), (V r).card = ∑ _ : ZMod (q^a), (p+1) := by
      rw [show ∑ r : ZMod (q^a), (V r).card = q^a*(p+1) by
        simpa [V] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ R]
      simp
    exact (Finset.sum_eq_sum_iff_of_le (fun t _ => (slice t).1)).mp eq r (Finset.mem_univ _)
  have sizes (r : ZMod (q^a)) : Arc (S r) ∧ (S r).card = p+1 := by
    have h' := (slice r).2 (by rw [size]; have := hp.two_le; omega)
    rw [size] at h'
    exact h'
  let A (x : Fin (q^a)) := S (x.val : ZMod (q^a))
  have witness (x : Fin (q^a)) (z : XY p) (hz : z ∈ A x) :
      ∃ i, (x.val:ℤ) ≡ (f i).1 [ZMOD (q^a:ℕ)] ∧ xy p (f i) = z := by
    obtain ⟨i,hi,ez⟩ := Finset.mem_image.mp hz
    refine ⟨i,?_,ez⟩
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact (Finset.mem_filter.mp hi).2.symm
  choose pick hx proj using witness
  classical
  let Y (x : Fin (q^a)) (z : XY p) := if h : z ∈ A x then (f (pick x z h)).2 else 0
  have good : Good (q^k) A Y := by
    let chooseI (i : Fin (q^a) × XY p) (hi : i.2 ∈ A i.1) := pick i.1 i.2 hi
    have inj {i j : Fin (q^a) × XY p} (hi : i.2 ∈ A i.1) (hj : j.2 ∈ A j.1)
        (eq : chooseI i hi = chooseI j hj) : i = j := by
      unfold chooseI at eq
      have ex := hx i.1 i.2 hi
      rw [eq] at ex
      refine Prod.ext (Fin.ext ((Int.natCast_modEq_iff.mp
        (ex.trans (hx j.1 j.2 hj).symm)).eq_of_lt_of_lt i.1.isLt j.1.isLt)) ?_
      rw [← proj i.1 i.2 hi,eq,proj]
    intro i j l hi hj hl ij il jl line zero
    apply cap (chooseI i hi) (chooseI j hj) (chooseI l hl)
      (fun he => ij (inj hi hj he)) (fun he => il (inj hi hl he)) (fun he => jl (inj hj hl he))
    apply (split co _ _ _).mpr
    constructor
    · have hY (u : Fin (q^a) × XY p) (hu : u.2 ∈ A u.1) :
          (pt Y u).2 ≡ (f (chooseI u hu)).2 [ZMOD (q^k:ℕ)] := by
        simp only [pt,Y,dite_eq_left hu,chooseI,Int.ModEq.refl]
      exact line_congr (hx _ _ hi) (hY i hi) (hx _ _ hj) (hY j hj)
        (hx _ _ hl) (hY l hl) line
    · rw [plane_det hp]
      simp only [chooseI,proj]
      exact zero
  have same := Repeat.rigid hq hp range up (overlap hp (hq.two_le.trans_lt lt)) a k A Y
    (fun x => (sizes _).1) (fun x => (sizes _).2) good
  apply lower_bound hq ha hp co f cap (S 0) (sizes 0).2
  intro z hz x
  have same' : S 0 = S (x.val:ZMod (q^a)) := by simpa [A] using same 0 x
  rw [same'] at hz
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hz
  refine ⟨i,?_,e⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (Finset.mem_filter.mp hi).2

#print axioms sharp
end Torus.Repeat
