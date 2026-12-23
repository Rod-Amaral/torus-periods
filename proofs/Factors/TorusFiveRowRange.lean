import TorusFiveRowMass
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}


theorem Oblique.big_bound (h : Oblique f) (odd : 2<p) (heavy : (big f).Nonempty) :
    3*(univ.image f).card ≤ p+3 := by
  obtain ⟨j,hj⟩ := heavy
  obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
  have bound : ∑ _i∈(big f).erase (f u), 3 ≤ ∑ i∈(big f).erase (f u), mass f i := by
    refine sum_le_sum ?_
    intro i hi
    exact lt_of_not_ge (mem_filter.mp (mem_erase.mp hi).2).2
  rw [sum_const,smul_eq_mul] at bound
  have gap := h.gap odd (x:=u) (mt regular_iff.mp (mem_filter.mp hj).2)
  change _ ≤ 2*mass f (f u) at gap
  have tot := big_total f
  rw [←sum_erase_add _ _ hj] at tot
  have sizes := pieces f
  have sc := h.small_count odd
  have count := card_erase_add_one hj
  omega

theorem Oblique.dichotomy (h : Oblique f) (odd : 2<p) :
    ((∃ a b c : F, a ≠ 0 ∧ ∀ x : F, f x = a*x^2+b*x+c) ∧
      2*(univ.image f).card=p+1) ∨ 3*(univ.image f).card ≤ p+3 := by
  by_cases hv : (big f).Nonempty
  · exact Or.inr (h.big_bound odd hv)
  have size (i) : rowSize f i ≤ 2 :=
    by_contra fun hn => hv ⟨f i,mem_filter.mpr ⟨mem_image_of_mem f (mem_univ i),hn⟩⟩
  have all : (regular f).card=p := by
    rw [eq_univ_of_forall (fun i => regular_iff.mpr (size i)),card_univ,ZMod.card]
  have hi := h.small_count odd
  have lo : ∑ i∈small f, mass f i ≤ ∑ _i∈small f, 2 :=
    sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
  rw [small_total,sum_const,smul_eq_mul] at lo
  have cnt := pieces f
  rw [not_nonempty_iff_eq_empty.mp hv,card_empty] at cnt
  have hp : Nat.Prime p := Fact.out
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two odd.ne'
  exact Or.inl ⟨h.quadratic_if odd (fun i => by have := size i; omega),by omega⟩

#print axioms Oblique.dichotomy
end Torus.RowGraph
