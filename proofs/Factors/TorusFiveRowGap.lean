import TorusFiveRowPolynomial
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

open Polynomial

theorem Oblique.gap (h : Oblique f) (odd : 2<p) (hx : x∉regular f) :
    (regular f).card+3 ≤ 2*rowSize f x := by
  have large : 2<rowSize f x := lt_of_not_ge (mt regular_iff.mpr hx)
  by_cases many : 2≤(regular f).card
  · obtain ⟨a,b,c,v⟩ := h.curve odd many
    let u := 2*a*x+b
    let d := 4*a*(a*x^2+b*x+c-f x)
    let R := obstruction f x u d
    obtain ⟨ne,size⟩ := h.bounded hx u d
    have sub : ((regular f).image (slope f x)).val ⊆ R.roots := by
      intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (show t∈(regular f).image (slope f x) from ht)
      apply (mem_roots ne).mpr
      rw [IsRoot.def,obstruction,eval_sub,eval_pow,gaps_eval,eval_mul,eval_sub,
        eval_pow,eval_sub,eval_X,eval_C,eval_C,eval_pow,eval_X,sub_eq_zero]
      exact v.discriminant h hx hy
    have bound := (card_le_degree_of_subset_roots sub).trans size
    rw [card_image_iff.mpr (h.directions hx),defects] at bound
    omega
  omega

theorem Oblique.quadratic_if (h : Oblique f) (odd : 2<p)
    (test : ∀ i, 2*rowSize f i < (regular f).card+3) :
    ∃ a b c : F, a ≠ 0 ∧ ∀ x : F, f x = a*x^2+b*x+c := by
  have all (x) : x∈regular f := by_contra fun hx => (test x).not_ge (h.gap odd hx)
  have size : 2≤(regular f).card := by
    rw [eq_univ_of_forall all,card_univ,ZMod.card]
    exact odd.le
  obtain ⟨a,b,c,v⟩ := h.curve odd size
  exact ⟨a,b,c,v.leading size,fun x => v.pt x (all x)⟩

#print axioms Oblique.gap
#print axioms Oblique.quadratic_if
end Torus.RowGraph
