import TorusFiveRowChoice
namespace Torus.RowGraph
open Finset Torus.Tree
variable {I : Type} {t : ℕ}
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}


theorem Oblique.multiplicity (h : Oblique f) (odd : 2<p) (heavy : 2<t) :
    (sizeClass f t).card ≤ t*(t+1) := by
  let R := ↥(sizeClass f t)
  choose u v hu hv diag using h.choice odd heavy
  let U : R → R → F := fun i j =>
    form (absent f (u i)) (v j-u i) (f (v j)-f (u i))
  let V : R → R → F := fun j i =>
    form (absent f (v j)) (v j-u i) (f (v j)-f (u i))
  let L : Powers t → R → F := sample v (f ∘ v)
  let M : Powers t → R → F := sample u (f ∘ u)
  have first (i) : U i∈Submodule.span F (Set.range L) := by
    have e := form_space (absent f (u i)) v (f ∘ v) (u i) (f (u i)) 1
    rw [absent_class h heavy (hu i)] at e
    simp only [one_mul] at e
    exact e
  have second (j) : V j∈Submodule.span F (Set.range M) := by
    have e := form_space (absent f (v j)) u (f ∘ u) (v j) (f (v j)) (-1)
    rw [absent_class h heavy (hv j)] at e
    simp only [neg_one_mul,neg_sub] at e
    exact e
  have off (i j : R) (ne : i≠j) : U i j+V j i=0 := by
    apply h.pair_identity
    · change mass f (f (u i))=mass f (f (v j))
      rw [hu,hv,(mem_filter.mp i.property).2,(mem_filter.mp j.property).2]
    rw [hu,hv]
    exact fun eq => ne (Subtype.ext eq)
  have b := diagonal_size U V L M first second diag off
  rwa [powers_card,Fintype.card_coe] at b

theorem digit_multiplicity {a b : ℕ} {z : ℕ → ℤ}
    (h : Pencil.Feasible p (a+1) b z) (odd : 2<p) (heavy : 2<t) :
    (sizeClass (root p z) t).card ≤ t*(t+1) :=
  h.oblique.multiplicity odd heavy

#print axioms Oblique.multiplicity
#print axioms digit_multiplicity
end Torus.RowGraph
