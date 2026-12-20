import TorusPlaneLine
import Mathlib.Tactic.FieldSimp

/-! # The cap number of the affine plane of odd prime order

Counting directions gives at most p+2 points. Equality would partition
an odd number of points into pairs on vertical lines. For the lower bound,
use the projective parametrization (1,t,t²) with one point at infinity.
A nonsquare d makes the linear form t²-d a valid denominator on the whole
parametrized conic.
-/

namespace Torus

private theorem fixed_free_even {k : ℕ} (f : Fin k → Fin k) (hinv : ∀ i, f (f i) = i)
    (hne : ∀ i, f i ≠ i) : Even k := by
  let e : Fin k ≃ Fin k := ⟨f, f, hinv, hinv⟩
  let P (i : Fin k) := i < f i
  have he (i : Fin k) : P i ↔ ¬P (e i) := by
    change i < f i ↔ ¬ f i < f (f i)
    rw [hinv,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (hne i).symm⟩
  let E := e.subtypeEquiv (p:=P) (q:=fun i => ¬ P i) he
  classical
  have eq := Fintype.card_congr E
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at eq
  have hle : Fintype.card {i // P i} ≤ k := by
    simpa using Fintype.card_le_of_injective (fun i : {i // P i} => i.val) Subtype.val_injective
  exact ⟨Fintype.card {i // P i}, by omega⟩

private def slope {p : ℕ} [Fact p.Prime] (x y : ZMod p) : Option (ZMod p) :=
  if x = 0 then none else some (y / x)

private theorem slope_eq {p : ℕ} [Fact p.Prime] {x y z w : ZMod p} (h : slope x y = slope z w) :
    x*w = y*z := by
  unfold slope at h
  split_ifs at h with hx hz hz
  · rw [hx,hz,zero_mul,mul_zero]
  · have e := (div_eq_div_iff hx hz).mp (Option.some.inj h)
    rw [mul_comm, e]

theorem plane_upper (p : ℕ) (hp : p.Prime) (ho : 2 < p) : tau p p ≤ p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,h⟩ := tau_spec hp.pos hp.pos
  let k := tau p p
  let s (i : Fin k) (j : {j : Fin k // j ≠ i}) :=
    slope ((↑(f j.val).1 : ZMod p) - ((f i).1 : ZMod p)) ((↑(f j.val).2 : ZMod p) - ((f i).2 : ZMod p))
  have inj (i : Fin k) : Function.Injective (s i) := by
    intro j l e
    by_contra hn
    apply h i j.val l.val j.property.symm l.property.symm (mt Subtype.ext hn)
    exact (plane_line hp _ _ _).mpr (slope_eq e)
  have num (i : Fin k) : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
    simpa only [Fintype.card_fin, Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun j => j = i)
  by_contra! more
  change p+1 < k at more
  have count := Fintype.card_le_of_injective _ (inj ⟨0,by omega⟩)
  rw [num, Fintype.card_option, ZMod.card] at count
  have partner (i : Fin k) : ∃ j : Fin k, j ≠ i ∧ (↑(f j).1 : ZMod p) = (f i).1 := by
    have bij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj i, by rw [num, Fintype.card_option, ZMod.card]; omega⟩
    obtain ⟨j,hj⟩ := bij.2 none
    refine ⟨j.val,j.property,?_⟩
    by_contra he
    simp [s,slope,sub_ne_zero.mpr he] at hj
  choose g ne first using partner
  have inv (i : Fin k) : g (g i) = i := by
    by_contra he
    apply h (g i) (g (g i)) i (ne _).symm (ne i) he
    apply (plane_line hp _ _ _).mpr
    rw [first (g i),first i,sub_self,zero_mul,mul_zero]
  have even := Nat.even_iff.mp (fixed_free_even g inv ne)
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

private theorem plane_nonsquare (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    ∃ d : ZMod p, ∀ t : ZMod p, t^2 - d ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    have nd : ¬p ∣ 2 := fun hd => (not_le_of_gt ho) (Nat.le_of_dvd (by decide) hd)
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  by_contra! h
  have surj : Function.Surjective (fun t : ZMod p => t^2) := by
    intro d
    obtain ⟨t,ht⟩ := h d
    exact ⟨t,sub_eq_zero.mp ht⟩
  have eq : (1 : ZMod p) = -1 := Finite.injective_iff_surjective.mpr surj (by simp)
  exact two (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp eq)

private def param {p : ℕ} [Fact p.Prime] (d : ZMod p) : Option (ZMod p) → ZMod p × ZMod p
  | none => (0,0)
  | some t => (1 / (t^2 - d), t / (t^2 - d))

private theorem param_det {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : ∀ t, t^2 - d ≠ 0)
    (i j k : Option (ZMod p)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ((param d j).1-(param d i).1)*((param d k).2-(param d i).2) ≠
    ((param d j).2-(param d i).2)*((param d k).1-(param d i).1) := by
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some y =>
      cases k with
      | none => contradiction
      | some z =>
        simp only [param, sub_zero]
        intro h
        field_simp [hd] at h
        exact jk (congrArg some h.symm)
  | some x =>
    cases j with
    | none =>
      cases k with
      | none => contradiction
      | some z =>
        simp only [param]
        intro h
        field_simp [hd] at h
        apply mul_ne_zero (show x-z ≠ 0 from sub_ne_zero.mpr (fun e => ik (congrArg some e))) (hd x)
        linear_combination h
    | some y =>
      cases k with
      | none =>
        simp only [param]
        intro h
        field_simp [hd] at h
        apply mul_ne_zero (show x-y ≠ 0 from sub_ne_zero.mpr (fun e => ij (congrArg some e))) (hd x)
        linear_combination -h
      | some z =>
        simp only [param]
        intro h
        field_simp [hd] at h
        have hxy : x-y ≠ 0 := sub_ne_zero.mpr (fun e => ij (congrArg some e))
        have hxz : x-z ≠ 0 := sub_ne_zero.mpr (fun e => ik (congrArg some e))
        have hyz : y-z ≠ 0 := sub_ne_zero.mpr (fun e => jk (congrArg some e))
        apply mul_ne_zero (mul_ne_zero (mul_ne_zero hxy hxz) hyz) (hd x)
        linear_combination -h

theorem plane (p : ℕ) (hp : p.Prime) (ho : 2 < p) : tau p p = p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  apply le_antisymm (plane_upper p hp ho)
  apply le_tau hp.pos
  obtain ⟨d,hd⟩ := plane_nonsquare p hp ho
  let e := (Fintype.equivFinOfCardEq (α := Option (ZMod p)) (n := p+1)
    (by rw [Fintype.card_option, ZMod.card])).symm
  let f : Fin (p+1) → Point := fun i =>
    (↑(param d (e i)).1.val, ↑(param d (e i)).2.val)
  refine ⟨f, ?_⟩
  intro i j k ij ik jk
  rw [plane_line hp]
  simp only [f, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact param_det hd (e i) (e j) (e k) (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)

end Torus
