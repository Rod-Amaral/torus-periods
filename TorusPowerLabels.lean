import TorusPowerSlope

/-! Sharp capacity for labels repeated at every horizontal index of a prime power. -/
namespace Torus.Tall
variable {q a k t m n : ℕ}

def Separate (m n : ℕ) {t : ℕ} (f : Fin t × Fin m → Point) : Prop :=
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → Line m n (f i) (f j) (f l) →
    i.1 ≠ j.1 ∧ i.1 ≠ l.1 ∧ j.1 ≠ l.1

theorem two_full (hm : 0 < m) (ht : 2 ≤ t) {f : Fin t × Fin m → Point}
    (h : Separate m n f) : tau m n = 2*m := by
  let e := (Fintype.equivFinOfCardEq (α := Fin 2 × Fin m) (n:=2*m) (by simp)).symm
  let F (i : Fin (2*m)) : Fin t × Fin m := (Fin.castLE ht (e i).1,(e i).2)
  have inj : Function.Injective F := by
    intro i j ij
    have eq := Prod.mk.inj ij
    exact e.injective (Prod.ext (Fin.ext (congrArg (@Fin.val t) eq.1)) eq.2)
  apply le_antisymm (tau_bound _ _)
  apply le_tau hm
  refine ⟨fun i => f (F i),?_⟩
  intro i j l ij il jl line
  obtain ⟨x,y,z⟩ := h _ _ _ (inj.ne ij) (inj.ne il) (inj.ne jl) line
  have ne {i j : Fin (2*m)} (d : (F i).1 ≠ (F j).1) : (e i).1.val ≠ (e j).1.val :=
    fun h => d (Fin.ext h)
  have := ne x
  have := ne y
  have := ne z
  omega

theorem uniform {f : Fin t × Fin m → Point} [NeZero m] (ht : 3 ≤ t)
    (h : Separate m n f) (w : Fin t × Fin m → ZMod m)
    (lines : ∀ d, ∀ i ∈ part Finset.univ w d, ∀ j ∈ part Finset.univ w d,
      ∀ l ∈ part Finset.univ w d, Line m n (f i) (f j) (f l))
    {i j} (eq : w i = w j) (same : i.1 = j.1) : i = j := by
  classical
  let V := part Finset.univ w
  have inj (d) (big : 3 ≤ (V d).card) : Set.InjOn Prod.fst (V d : Set (Fin t × Fin m)) := by
    intro x hx y hy same
    by_contra xy
    have lt : ({x,y} : Finset _).card < (V d).card := by simp [xy]; omega
    obtain ⟨z,hz,nz⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nz
    exact (h x y z xy (Ne.symm nz.1) (Ne.symm nz.2) (lines d _ hx _ hy _ hz)).1 same
  have small (d) : (V d).card ≤ t := by
    by_cases big : 3 ≤ (V d).card
    · rw [← Finset.card_image_of_injOn (inj d big)]
      simpa using Finset.card_le_univ ((V d).image Prod.fst)
    omega
  have sum : ∑ d, (V d).card = ∑ _ : ZMod m, t := by
    rw [show ∑ d, (V d).card = (Finset.univ : Finset (Fin t × Fin m)).card by
      simpa [V,part] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ w]
    simp [Nat.mul_comm]
  have size := (Finset.sum_eq_sum_iff_of_le (fun d _ => small d)).mp sum (w j) (Finset.mem_univ _)
  exact inj (w j) (by rw [size]; exact ht) (mem_part.mpr ⟨Finset.mem_univ _,eq⟩)
    (mem_part.mpr ⟨Finset.mem_univ _,rfl⟩) same

theorem common_digit (hq : q.Prime) (ha : 0 < a) (ht : 3 ≤ t)
    {f : Fin t × Fin (q^a) → Point} (h : Separate (q^a) n f)
    (i : Fin t) (x y : Fin (q^a)) : (f (i,y)).2 ≡ (f (i,x)).2 [ZMOD q] := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  by_contra ne
  obtain ⟨c,hc⟩ := shift hq ha ne (↑(f (i,y)).1) (↑(f (i,x)).1)
  have top := tilt (n:=q^a) (b:=n) f Finset.univ 1 (by simp [Int.ModEq]) c
  simp only [Int.ediv_one] at top
  have eq := uniform ht h (fun u => (f u).1-c*↑(f u).2) top (i:=(i,y)) (j:=(i,x)) hc rfl
  exact ne (by rw [eq])

private def lower (q : ℕ) (A : Point) : Point := (A.1,A.2 / q)

/-- Removing one common low digit preserves the rule. -/
private theorem raise_line {A B C : Point}
    (hb : B.2 ≡ A.2 [ZMOD q]) (hc : C.2 ≡ A.2 [ZMOD q])
    (hl : Line m (q^k) (lower q A) (lower q B) (lower q C)) :
    Line m (q^(k+1)) A B C := by
  obtain ⟨i,j,u,v,hx,hy,hz,hw⟩ := hl
  have lift {D : Point} {a : ℤ} (h : D.2 ≡ A.2 [ZMOD q])
      (hd : (lower q D).2 - (lower q A).2 ≡ a*v [ZMOD (q^k : ℕ)]) :
      D.2 - A.2 ≡ a*((q : ℤ)*v) [ZMOD (q^(k+1) : ℕ)] := by
    have d := Int.emod_add_mul_ediv D.2 q
    have e := Int.emod_add_mul_ediv A.2 q
    unfold Int.ModEq at h
    rw [h] at d
    have hd' : D.2 - A.2 = (q:ℤ)*(D.2/q-A.2/q) := by
      linear_combination e-d
    rw [hd',pow_succ',Nat.cast_mul,mul_left_comm a]
    exact hd.mul_left'
  exact ⟨i,j,u,q*v,hx,lift hb hy,hz,lift hc hw⟩


theorem carry (hq : q.Prime) (ha : 0 < a) {f : Fin t × Fin (q^a) → Point}
    (h : Separate (q^a) (q^k) f) :
    t ≤ q^(k+1 - (exactFormula (q^a)).factorization q) := by
  classical
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let e := (exactFormula (q^a)).factorization q
  change t ≤ q^(k+1-e)
  induction k generalizing t with
  | zero =>
    by_cases few : t ≤ 1
    · exact few.trans (Nat.pow_pos hq.pos)
    have full := two_full (Nat.pow_pos hq.pos) (show 2 ≤ t by omega) h
    have low := full_lower hq ha full
    unfold floorExp at low
    split at low <;> omega
  | succ k ih =>
    by_cases few : t ≤ 1
    · exact few.trans (Nat.pow_pos hq.pos)
    have full := two_full (Nat.pow_pos hq.pos) (show 2 ≤ t by omega) h
    have low : e ≤ k+1 := (power_full_iff hq ha).mp full
    rw [show k+1+1-e = (k+1-e)+1 by omega, pow_succ']
    by_cases small : t ≤ 2
    · exact (small.trans hq.two_le).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq.pos))
    have top := common_digit hq ha (by omega : 3 ≤ t) h
    let digit : Fin t → ZMod q := fun i => (f (i,0)).2
    let fiber (d : ZMod q) := {i : Fin t // digit i = d}
    have bound (d : ZMod q) : Fintype.card (fiber d) ≤ q^(k+1-e) := by
      let F := (Fintype.equivFin (fiber d)).symm
      let g (i : Fin (Fintype.card (fiber d))) := (F i).val
      have inj : Function.Injective g := fun _ _ he => F.injective (Subtype.ext he)
      let L := Fin (Fintype.card (fiber d)) × Fin (q^a)
      let rep (x : L) := (g x.1,x.2)
      have ir : Function.Injective rep := by
        intro x y he
        have eq := Prod.mk.inj he
        exact Prod.ext (inj eq.1) eq.2
      have same (x y : L) : (f (rep x)).2 ≡ (f (rep y)).2 [ZMOD q] := by
        have eq : (f (g x.1,0)).2 ≡ (f (g y.1,0)).2 [ZMOD q] :=
          (ZMod.intCast_eq_intCast_iff _ _ _).mp ((F x.1).property.trans (F y.1).property.symm)
        exact (top _ 0 _).trans (eq.trans (top _ _ 0))
      apply ih (f:=fun i => lower q (f (rep i)))
      intro x y z xy xz yz line
      obtain ⟨s,u,v⟩ := h _ _ _ (ir.ne xy) (ir.ne xz) (ir.ne yz)
        (raise_line (same y x) (same z x) line)
      exact ⟨fun h => s (congrArg g h),fun h => u (congrArg g h),fun h => v (congrArg g h)⟩
    let idx (d : ZMod q) : fiber d ↪ Fin (q^(k+1-e)) :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using bound d))
    let enc : (Σ d, fiber d) ↪ (Σ _ : ZMod q, Fin (q^(k+1-e))) :=
      Function.Embedding.sigmaMap (Function.Embedding.refl _) idx
    let code := (Equiv.sigmaFiberEquiv digit).symm.toEmbedding.trans
      (enc.trans (Equiv.sigmaEquivProd _ _).toEmbedding)
    simpa using Fintype.card_le_of_embedding code

theorem label_capacity (hq : q.Prime) (ha : 0 < a) (ht : 2 ≤ t) :
    (∃ f : Fin t × Fin (q^a) → Point, Separate (q^a) (q^k) f) ↔
      (exactFormula (q^a)).factorization q + (Nat.clog q t - 1) ≤ k := by
  let e := (exactFormula (q^a)).factorization q
  constructor
  · rintro ⟨f,h⟩
    have lo := (power_full_iff hq ha).mp (two_full (Nat.pow_pos hq.pos) ht h)
    have hi := (Nat.clog_le_iff_le_pow hq.one_lt).mpr (carry hq ha h)
    omega
  · intro hk
    let _ : Fact q.Prime := ⟨hq⟩
    have he : e + (Nat.clog q t - 1) ≤ k := hk
    have hh : t ≤ q^(k-e+1) :=
      (Nat.clog_le_iff_le_pow hq.one_lt).mp (by omega)
    have full : tau (q^a) (q^e) = 2*q^a := (power_full_iff hq ha).mpr le_rfl
    have arr := Transfer.localCap ha full hh
    rw [Nat.add_sub_of_le (by omega : e ≤ k)] at arr
    exact arr

#print axioms label_capacity

end Torus.Tall
