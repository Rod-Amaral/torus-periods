import TorusFiveTranslate

/-! If two columns are singletons and all slopes occur at each, then the
    products of the horizontal displacements to the other points agree. -/
namespace Torus.Five
open Finset
section Product
variable {p : ℕ} [Fact (Nat.Prime p)] {ι : Type} [Fintype ι]

theorem nonzero_prod (N : Fintype.card ι = p-1) (f : ι → ZMod p)
    (inj : Function.Injective f) (nz : ∀ i, f i ≠ 0) :
    ∏ i, f i = ∏ z ∈ (univ : Finset (ZMod p)).erase 0, z := by
  have E : univ.image f = (univ : Finset (ZMod p)).erase 0 := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨nz i,mem_univ _⟩
    rw [card_erase_of_mem (mem_univ _),card_image_of_injective _ inj,
      card_univ,card_univ,ZMod.card,N]
  rw [← E,prod_image inj.injOn]

theorem displacement (N : Fintype.card ι = p-1) (x y r t : ZMod p) (xy : x ≠ y)
    (u v : ι → ZMod p) (hx : ∀ i, u i ≠ x) (hy : ∀ i, u i ≠ y)
    (sx : Function.Injective fun i => (v i-r)/(u i-x))
    (sy : Function.Injective fun i => (v i-t)/(u i-y))
    (away : ∀ i, (v i-r)/(u i-x) ≠ (t-r)/(y-x)) :
    ∏ i, (u i-x) = ∏ i, (u i-y) := by
  let m := (t-r)/(y-x)
  let w (i) := v i-r-m*(u i-x)
  have ex (i) : w i / (u i-x) = (v i-r)/(u i-x)-m := by
    unfold w
    rw [sub_div,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hx i))]
  have ey (i) : w i / (u i-y) = (v i-t)/(u i-y)-m := by
    have e : m*(y-x) = t-r := div_mul_cancel₀ _ (sub_ne_zero.mpr xy.symm)
    have h : w i = v i-t-m*(u i-y) := by unfold w;linear_combination -e
    rw [h,sub_div,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hy i))]
  have nx (i) : w i/(u i-x) ≠ 0 := by rw [ex]; exact sub_ne_zero.mpr (away i)
  have nw (i) : w i ≠ 0 := fun h => nx i (by rw [h,zero_div])
  have ny (i) : w i/(u i-y) ≠ 0 := div_ne_zero (nw i) (sub_ne_zero.mpr (hy i))
  have eq := (nonzero_prod N _ (fun i j h => sx (sub_left_inj.mp
    (show (v i-r)/(u i-x)-m = (v j-r)/(u j-x)-m by rw [← ex,← ex];exact h))) nx).trans
    (nonzero_prod N _ (fun i j h => sy (sub_left_inj.mp
    (show (v i-t)/(u i-y)-m = (v j-t)/(u j-y)-m by rw [← ey,← ey];exact h))) ny).symm
  have a : ∏ i, (u i-x) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hx i)
  have b : ∏ i, (u i-y) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hy i)
  have c : ∏ i, w i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => nw i
  rw [prod_div_distrib,prod_div_distrib,div_eq_div_iff a b] at eq
  exact (mul_left_cancel₀ c eq).symm

#print axioms displacement
end Product
end Torus.Five
