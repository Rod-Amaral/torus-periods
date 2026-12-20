import TorusCRT
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log

/-!
# Counting repeated labels above a common set of plane points

A label has one occurrence in each of the q rows. Any line containing
two copies of the same label is forbidden to contain a third point.
The result below uses only this local condition, independently of how
the labels arise.
-/

namespace Torus

namespace Labels

variable {q k t : ℕ}

def Rows (f : Fin t → Fin q → Point) : Prop :=
  ∀ i x, (f i x).1 ≡ (x.val : ℤ) [ZMOD q]

def Rule (k : ℕ) (f : Fin t → Fin q → Point) : Prop :=
  ∀ i j x y z, x ≠ y → (i ≠ j ∨ (z ≠ x ∧ z ≠ y)) →
    ¬Line q (q^k) (f i x) (f i y) (f j z)

variable {f : Fin t → Fin q → Point}

private theorem at_zero (hq : q.Prime) (row : Rows f) (rule : Rule k f) :
    t ≤ q^k := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let code : Fin t → ZMod (q^k) := fun i => (f i 0).2
  have inj : Function.Injective code := by
    intro i j e
    by_contra hn
    let x : Fin q := ⟨1, hq.one_lt⟩
    have neq : 0 ≠ x := fun h => by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    apply rule i j 0 x 0 neq (Or.inl hn)
    have h₁ := (row j 0).trans (row i 0).symm
    have h₂ : (f j 0).2 ≡ (f i 0).2 [ZMOD (q^k : ℕ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp e.symm
    exact ⟨1, 0, (f i x).1 - (f i 0).1, (f i x).2 - (f i 0).2,
      by simp, by simp, by simpa using h₁.sub_right (f i 0).1,
      by simpa using h₂.sub_right (f i 0).2⟩
  simpa using Fintype.card_le_of_injective code inj

private theorem level_zero (hq : 2 < q) (ht : 0 < t) (rule : Rule 0 f) : False := by
  let i : Fin t := ⟨0, ht⟩
  let x : Fin q := ⟨0, by omega⟩
  let y : Fin q := ⟨1, by omega⟩
  let z : Fin q := ⟨2, hq⟩
  apply rule i i x y z (by simp [x,y]) (Or.inr (by simp [x,y,z]))
  exact ⟨(f i y).1 - (f i x).1, (f i z).1 - (f i x).1, 1, 0,
    by simp, by simp [Int.ModEq], by simp, by simp [Int.ModEq]⟩

private theorem affine {A B C : Point} (u : ℤ)
    (hb : B.2 - A.2 ≡ (B.1 - A.1)*u [ZMOD q])
    (hc : C.2 - A.2 ≡ (C.1 - A.1)*u [ZMOD q]) :
    Line q q A B C ∧ Line q q A C B ∧ Line q q B C A := by
  refine ⟨⟨B.1-A.1,C.1-A.1,1,u,by simp,hb,by simp,hc⟩,
    ⟨C.1-A.1,B.1-A.1,1,u,by simp,hc,by simp,hb⟩,
    ⟨C.1-B.1,A.1-B.1,1,u,by simp,?_,by simp,?_⟩⟩
  · simpa only [← sub_mul, sub_sub_sub_cancel_right] using hc.sub hb
  · simpa only [← neg_mul, neg_sub] using hb.neg

/-- Two labels would give 2(q-1) distinct nonvertical slopes at
one point. This exceeds q for every odd prime. -/
private theorem level_one (hq : q.Prime) (ho : 2 < q) (row : Rows f)
    (rule : Rule 1 f) : t ≤ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_contra! h
  let l : Bool → Fin t := fun b => if b then ⟨1,h⟩ else ⟨0,by omega⟩
  have linj : Function.Injective l := by
    intro i j
    cases i <;> cases j <;> simp [l]
  let r : Fin (q-1) → Fin q := fun i => ⟨i.val + 1, by omega⟩
  have rinj : Function.Injective r := by
    intro i j e
    have he : i.val + 1 = j.val + 1 := congrArg Fin.val e
    omega
  have nz (i : Fin (q-1)) : 0 ≠ r i := fun e => by
    have : 0 = i.val + 1 := congrArg Fin.val e
    omega
  let A := f (l false) 0
  let P (v : Bool × Fin (q-1)) := f (l v.1) (r v.2)
  have slope (v : Bool × Fin (q-1)) :
      ∃ u : ZMod q, (P v).2 - A.2 ≡ ((P v).1 - A.1)*u.val [ZMOD q] := by
    have hx : (((P v).1 - A.1 : ℤ) : ZMod q) ≠ 0 := by
      intro hx
      rw [Int.cast_sub, sub_eq_zero] at hx
      have hh := (row (l v.1) (r v.2)).symm.trans
        (((ZMod.intCast_eq_intCast_iff _ _ _).mp hx).trans (row (l false) 0))
      exact nz v.2 (Fin.ext ((Int.natCast_modEq_iff.mp hh).eq_of_lt_of_lt (r v.2).isLt
        (0 : Fin q).isLt).symm)
    refine ⟨(((P v).1 - A.1 : ℤ) : ZMod q)⁻¹ * (((P v).2 - A.2 : ℤ) : ZMod q), ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hx]
  choose s hs using slope
  have inj : Function.Injective s := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have sy := hs (b,y)
    rw [← e] at sy
    obtain ⟨a₁,a₂,a₃⟩ := affine _ (hs (a,x)) sy
    unfold Rule at rule
    simp only [pow_one] at rule
    by_cases ha : a = false
    · subst a
      by_cases hb : b = false
      · subst b
        by_cases xy : x = y
        · rw [xy]
        exact (rule _ _ _ _ _ (nz x) (Or.inr ⟨(nz y).symm,rinj.ne (Ne.symm xy)⟩) a₁).elim
      exact (rule _ _ _ _ _ (nz x) (Or.inl (linj.ne (Ne.symm hb))) a₁).elim
    by_cases hb : b = false
    · subst b
      exact (rule _ _ _ _ _ (nz y) (Or.inl (linj.ne (Ne.symm ha))) a₂).elim
    have ab : b = a := by cases a <;> cases b <;> simp_all
    subst b
    by_cases xy : x = y
    · rw [xy]
    exact (rule _ _ _ _ _ (rinj.ne xy) (Or.inl (linj.ne ha)) a₃).elim
  have bound := Fintype.card_le_of_injective s inj
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card] at bound
  omega




/-- A secant of a varying label whose endpoints differ in the low digit
of the second coordinate contains every lift of every cell on it. -/
private theorem slope_y (hq : q.Prime) {A B : Point}
    (hne : ¬B.2 ≡ A.2 [ZMOD q]) :
    ∃ u : ℤ, ∀ C : Point, C.1 - A.1 ≡ (C.2 - A.2)*u [ZMOD q] →
      Line q (q^k) A B C := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (((B.2 - A.2 : ℤ)) : ZMod q) ≠ 0 := by
    rw [Int.cast_sub, sub_ne_zero, Ne, ZMod.intCast_eq_intCast_iff]
    exact hne
  let v : ZMod q := (((B.2 - A.2 : ℤ)) : ZMod q)⁻¹ * (((B.1 - A.1 : ℤ)) : ZMod q)
  refine ⟨v.val, fun C h => ⟨B.2-A.2,C.2-A.2,v.val,1,?_,by simp,h,by simp⟩⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (mul_inv_cancel_left₀ hn _).symm

private theorem varying (hq : q.Prime) (row : Rows f) (rule : Rule k f)
    (diff : ∃ i x y, ¬(f i y).2 ≡ (f i x).2 [ZMOD q]) : t ≤ q := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have varies (j : Fin t) : ∃ y, ¬(f j y).2 ≡ (f j 0).2 [ZMOD q] := by
    by_contra! constant
    obtain ⟨i,x,y,hne⟩ := diff
    have ij : i ≠ j := by
      rintro rfl
      exact hne ((constant y).trans (constant x).symm)
    have xy : x ≠ y := by rintro rfl; exact hne (Int.ModEq.refl _)
    obtain ⟨u,hu⟩ := slope_y (k:=k) hq hne
    let pos : ℤ := (f i x).1 + ((f j 0).2 - (f i x).2)*u
    let z : Fin q := ⟨(pos : ZMod q).val, ZMod.val_lt _⟩
    have hz : (z.val : ℤ) ≡ pos [ZMOD q] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
      exact ZMod.natCast_zmod_val _
    apply rule i j x y z xy (Or.inl ij)
    apply hu
    have he := ((row j z).trans hz).sub_right (f i x).1
    simp only [pos,add_sub_cancel_left] at he
    exact he.trans (((constant z).symm.sub_right (f i x).2).mul_right u)
  let code : Fin t → ZMod q := fun i => (f i 0).2
  have inj : Function.Injective code := by
    intro i j e
    by_contra hij
    obtain ⟨y,hne⟩ := varies i
    have ne : 0 ≠ y := by rintro rfl; exact hne (Int.ModEq.refl _)
    obtain ⟨u,hu⟩ := slope_y (k:=k) hq hne
    apply rule i j 0 y 0 ne (Or.inl hij)
    apply hu
    have h₁ := ((row j 0).trans (row i 0).symm).sub_right (f i 0).1
    have h₂ : (f j 0).2 ≡ (f i 0).2 [ZMOD q] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp e.symm
    have h₃ := (h₂.sub_right (f i 0).2).mul_right u
    simp only [sub_self,zero_mul] at h₁ h₃
    exact h₁.trans h₃.symm
  simpa using Fintype.card_le_of_injective code inj



private def lower (q : ℕ) (A : Point) : Point := (A.1,A.2 / q)

/-- Removing one common low digit preserves the rule. -/
private theorem raise_line {A B C : Point}
    (hb : B.2 ≡ A.2 [ZMOD q]) (hc : C.2 ≡ A.2 [ZMOD q])
    (hl : Line q (q^k) (lower q A) (lower q B) (lower q C)) :
    Line q (q^(k+1)) A B C := by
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

private theorem odd_bound (hq : q.Prime) (ho : 2 < q) (row : Rows f)
    (rule : Rule (k+1) f) : t ≤ q^k := by
  classical
  induction k generalizing t with
  | zero => simpa only [pow_zero] using level_one hq ho row rule
  | succ k ih =>
    by_cases h : ∃ i x y, ¬(f i y).2 ≡ (f i x).2 [ZMOD q]
    · exact (varying hq row rule h).trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ k+1 by omega))
    push Not at h
    let _ : NeZero q := ⟨hq.ne_zero⟩
    let digit : Fin t → ZMod q := fun i => (f i 0).2
    let fiber (d : ZMod q) := {i : Fin t // digit i = d}
    have bound (d : ZMod q) : Fintype.card (fiber d) ≤ q^k := by
      let e := (Fintype.equivFin (fiber d)).symm
      let g (i : Fin (Fintype.card (fiber d))) := (e i).val
      have inj : Function.Injective g := fun _ _ he => e.injective (Subtype.ext he)
      let l (i : Fin (Fintype.card (fiber d))) (x : Fin q) := lower q (f (g i) x)
      apply ih (f:=l) (fun i x => row (g i) x)
      intro i j x y z xy diff hl
      have eq : (f (g j) 0).2 ≡ (f (g i) 0).2 [ZMOD q] :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mp ((e j).property.trans (e i).property.symm)
      have hz := (h (g j) 0 z).trans (eq.trans (h (g i) x 0))
      exact rule _ _ _ _ _ xy (diff.imp_left inj.ne) (raise_line (h (g i) x y) hz hl)
    let idx (d : ZMod q) : fiber d ↪ Fin (q^k) :=
      Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using bound d))
    let enc : (Σ d, fiber d) ↪ (Σ _ : ZMod q, Fin (q^k)) :=
      Function.Embedding.sigmaMap (Function.Embedding.refl _) idx
    let e := (Equiv.sigmaFiberEquiv digit).symm.toEmbedding.trans
      (enc.trans (Equiv.sigmaEquivProd _ _).toEmbedding)
    simpa [pow_succ'] using Fintype.card_le_of_embedding e

end Labels

/-- A common set of t labels, one copy per row, forces the indicated height. -/
theorem label_bound {q k t : ℕ} (hq : q.Prime) (ht : 0 < t)
    (f : Fin t → Fin q → Point) (row : ∀ i x, (f i x).1 ≡ (x.val:ℤ) [ZMOD q])
    (h : ∀ i j x y z, x ≠ y → (i ≠ j ∨ (z ≠ x ∧ z ≠ y)) →
      ¬Line q (q^k) (f i x) (f i y) (f j z)) :
    Nat.clog q t + cost q 1 ≤ k := by
  by_cases hq2 : q = 2
  · have hh := (Nat.clog_le_iff_le_pow hq.one_lt).mpr (Labels.at_zero (f:=f) hq row h)
    simpa [cost,hq2] using hh
  have ho : 2 < q := by have := hq.two_le; omega
  cases k with
  | zero => exact (Labels.level_zero (f:=f) ho ht h).elim
  | succ k =>
    have hh := (Nat.clog_le_iff_le_pow hq.one_lt).mpr (Labels.odd_bound (f:=f) hq ho row h)
    simp [cost,hq2,hh]

end Torus
