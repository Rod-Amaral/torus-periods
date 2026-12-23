import TorusFiveUniversalRigid
namespace Torus.Ovals
open Tall Repeat
variable {m n p q r s a b : ℕ}


def Labels (m n t : ℕ) := ∃ f : Fin t × Fin m → Point, Separate m n f

private theorem from_common (hp : p.Prime)
    (co : Nat.Coprime (m*n) (p*p)) {ι : Type} (f : ι → Point)
    (cap : Cap (m*p) (n*p) f)
    (S : Finset (XY p)) (hc : S.card = p+1)
    (common : ∀ z ∈ S, ∀ x : Fin m,
       ∃ i, (f i).1 ≡ (x.val:ℤ) [ZMOD (m:ℕ)] ∧ xy p (f i) = z) :
    Labels m n (p+1) := by
  let e := (Finset.equivFinOfCardEq hc).symm
  have rep (i : Fin (p+1)) (x : Fin m) := common _ (e i).property x
  choose pick row proj using rep
  have inj (i j : Fin (p+1)) (x y : Fin m) (h : pick i x = pick j y) : i = j ∧ x = y := by
    constructor
    · apply e.injective
      apply Subtype.ext
      rw [← proj i x, h, proj j y]
    · have hxy := (row i x).symm
      rw [h] at hxy
      exact Fin.ext ((Int.natCast_modEq_iff.mp (hxy.trans (row j y))).eq_of_lt_of_lt x.isLt y.isLt)
  let g (i : Fin (p+1) × Fin m) := pick i.1 i.2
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


theorem labels_of_plane (hp : p.Prime) (odd : 2<p) (hm : 0<m) (hn : 0<n)
    (large : ∀ q ∈ m.primeFactors, Linear.Range q p)
    (co : (m*n).Coprime (p*p)) (max : tau (m*p) (n*p) = m*(p+1)) :
    Labels m n (p+1) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have up := (plane p hp odd).le
  have h := tau_spec (Nat.mul_pos hm hp.pos) (Nat.mul_pos hn hp.pos)
  rw [max] at h
  obtain ⟨f,cap⟩ := h
  let R (i : Fin (m*(p+1))) : ZMod m := (f i).1
  let V (r : ZMod m) := Finset.univ.filter (fun i => R i = r)
  let S (r : ZMod m) := (V r).image (fun i => xy p (f i))
  have loc (r : ZMod m) : ∀ i ∈ V r, ∀ j ∈ V r, ∀ l ∈ V r,
      Line m n (f i) (f j) (f l) := by
    intro i hi j hj l hl
    have eq (z) (hz : z ∈ V r) : (f z).1 ≡ (f i).1 [ZMOD (m:ℕ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp
        ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hi).2.symm)
    refine ⟨(f j).2-(f i).2, (f l).2-(f i).2, 0,1,?_,?_,?_,?_⟩
    · simpa using (eq _ hj).sub_right (f i).1
    · simp
    · simpa using (eq _ hl).sub_right (f i).1
    · simp
  have slice (r : ZMod m) := plane_slice co hp up f cap (V r) (loc r)
  have size (r : ZMod m) : (V r).card = p+1 := by
    have eq : ∑ r : ZMod m, (V r).card = ∑ _ : ZMod m, (p+1) := by
      rw [show ∑ r : ZMod m, (V r).card = m*(p+1) by
        simpa [V] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ R]
      simp
    exact (Finset.sum_eq_sum_iff_of_le (fun t _ => (slice t).1)).mp eq r (Finset.mem_univ _)
  have sizes (r : ZMod m) : Arc (S r) ∧ (S r).card = p+1 := by
    have h' := (slice r).2 (by rw [size]; have := hp.two_le; omega)
    rw [size] at h'
    exact h'
  let A (x : Fin m) := S (x.val : ZMod m)
  have witness (x : Fin m) (z : XY p) (hz : z ∈ A x) :
      ∃ i, (x.val:ℤ) ≡ (f i).1 [ZMOD (m:ℕ)] ∧ xy p (f i) = z := by
    obtain ⟨i,hi,ez⟩ := Finset.mem_image.mp hz
    refine ⟨i,?_,ez⟩
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact (Finset.mem_filter.mp hi).2.symm
  choose pick hx proj using witness
  classical
  let Y (x : Fin m) (z : XY p) := if h : z ∈ A x then (f (pick x z h)).2 else 0
  have good : Good n A Y := by
    let chooseI (i : Fin m × XY p) (hi : i.2 ∈ A i.1) := pick i.1 i.2 hi
    have inj {i j : Fin m × XY p} (hi : i.2 ∈ A i.1) (hj : j.2 ∈ A j.1)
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
    · have hY (u : Fin m × XY p) (hu : u.2 ∈ A u.1) :
          (pt Y u).2 ≡ (f (chooseI u hu)).2 [ZMOD (n:ℕ)] := by
        simp only [pt,Y,dite_eq_left hu,chooseI,Int.ModEq.refl]
      exact line_congr (hx _ _ hi) (hY i hi) (hx _ _ hj) (hY j hj)
        (hx _ _ hl) (hY l hl) line
    · rw [plane_det hp]
      simp only [chooseI,proj]
      exact zero
  have same := rigid_all hp hn hm large A Y
    (fun x => (sizes _).1) (fun x => (sizes _).2) good
  apply from_common hp co f cap (S 0) (sizes 0).2
  intro z hz x
  have same' : S 0 = S (x.val:ZMod m) := by simpa [A] using same 0 x
  rw [same'] at hz
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hz
  refine ⟨i,?_,e⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (Finset.mem_filter.mp hi).2


#print axioms labels_of_plane
end Torus.Ovals
