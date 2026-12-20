import TorusFiveDigitTurn

/-! No change in the private digit is possible at any depth.
Consequently the two full row images agree. -/
namespace Torus.BinaryCases.Board
open Finset Tall
variable {p k : ℕ} [NeZero p] {D : Board p k}

theorem advance (pr : Rigid.Complete p false) (hr : Rigid.Complete p true)
    (big : 17 ≤ p) {m : ℤ} (base : D.Common m) :
    ∀ i ∈ D.free, ∀ j ∈ D.free, D.digit m i = D.digit m j := by
  by_cases small : (D.shelf 0 ∩ D.shelf 1).card ≤ 1
  · exact one_common big base small
  have large := Nat.lt_of_not_ge small
  intro i hi j hj
  by_cases e : D.row i = D.row j
  · obtain ⟨l,hl,diff⟩ := opposite (mem_free.mp hi)
    have free := mem_free.mpr hl
    exact (forced_pair pr hr base large hi free diff).trans
      (forced_pair pr hr base large hj free (e ▸ diff)).symm
  exact forced_pair pr hr base large hi hj e

theorem all_digits (D : Board p k) (pr : Rigid.Complete p false)
    (hr : Rigid.Complete p true) (big : 17 ≤ p) (a : ℕ) :
    D.Common (↑(2^a : ℕ)) := by
  induction a with
  | zero =>
    rw [pow_zero,Nat.cast_one]
    exact fun i _ j _ => D.first i j
  | succ a ih =>
    rw [pow_succ]
    intro i hi j hj
    exact Repeat.join (ih i hi j hj)
      ((ZMod.intCast_eq_intCast_iff ..).mp (advance pr hr big ih i hi j hj))

theorem equal (D : Board p k) (pr : Rigid.Complete p false)
    (hr : Rigid.Complete p true) (big : 17 ≤ p) : D.shelf 0 = D.shelf 1 := by
  by_contra diff
  have base := D.all_digits pr hr big k
  apply not_le.mpr (private_most diff)
  apply (slice_arc Nat.prime_two D.hp D.ho (plane p D.hp D.ho).le D.f D.cap D.free _).1
  intro i hi j hj l hl
  refine ⟨(D.f j).1-(D.f i).1,(D.f l).1-(D.f i).1,1,0,by rw [mul_one],?_,by rw [mul_one],?_⟩
  · simpa using (base j hj i hi).sub_right (D.f i).2
  simpa using (base l hl i hi).sub_right (D.f i).2

omit [NeZero p] in
theorem capacity (agree : D.shelf 0 = D.shelf 1) : p+1 ≤ 2^k := by
  let Y (i) : ZMod (2^k) := (D.f i).2
  have inj : Set.InjOn Y (slots D.row 0) := by
    intro i hi j hj y
    by_contra ij
    have ri := mem_slots.mp hi
    have rj := mem_slots.mp hj
    have z := D.contains i
    rw [ri,agree] at z
    obtain ⟨l,hl,h⟩ := mem_image.mp z
    have rl := mem_slots.mp hl
    have il : i ≠ l := fun e => zero_ne_one (ri.symm.trans ((congrArg D.row e).trans rl))
    have jl : j ≠ l := fun e => zero_ne_one (rj.symm.trans ((congrArg D.row e).trans rl))
    apply D.cap _ _ _ ij il jl
    apply (split (split_aux Nat.prime_two D.hp D.ho k) _ _ _).mpr
    constructor
    · have a : (D.f j).1 ≡ (D.f i).1 [ZMOD (2:ℕ)] :=
        (ZMod.intCast_eq_intCast_iff ..).mp (rj.trans ri.symm)
      have b : (D.f j).2 ≡ (D.f i).2 [ZMOD (2^k:ℕ)] := (ZMod.intCast_eq_intCast_iff ..).mp y.symm
      exact ⟨0,1,(D.f l).1-(D.f i).1,(D.f l).2-(D.f i).2,
        by simpa using a.sub_right (D.f i).1,by simpa using b.sub_right (D.f i).2,
        by rw [one_mul],by rw [one_mul]⟩
    rw [plane_det D.hp]
    change det (D.tag i) (D.tag j) (D.tag l) = 0
    rw [h]
    simp [det]
  have bound := card_le_univ ((slots D.row 0).image Y)
  rw [card_image_of_injOn inj,(size D.rows 0).1,ZMod.card] at bound
  exact bound

theorem threshold (D : Board p k) (pr : Rigid.Complete p false)
    (hr : Rigid.Complete p true) (big : 17 ≤ p) : p+1 ≤ 2^k :=
  capacity (D.equal pr hr big)

#print axioms threshold
end Torus.BinaryCases.Board
