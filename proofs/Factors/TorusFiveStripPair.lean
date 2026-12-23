import TorusFiveStripBudget
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

theorem Family.meet (a : Family f V u z) (h : Grid q p f) {i j}
    (hi : i∈V) (hj : j∈V) (eq : cell q (f i)=cell q (f j)) (ne : i≠j) :
    ∃ L : P × P, i∈stripe f V L ∧ j∈stripe f V L := by
  have nr : col p (f i)≠col p (f j) := by
    intro e
    exact ne (h.single (congrArg Prod.fst eq) ((a _ hi).1.trans (a _ hj).1.symm) e)
  let t := (high p (f i)-high p (f j))/(col p (f i)-col p (f j))
  have g : t*(col p (f i)-col p (f j))=high p (f i)-high p (f j) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr nr)
  refine ⟨(t,ordinate t (f i)),mem_filter.mpr ⟨hi,rfl⟩,mem_filter.mpr ⟨hj,?_⟩⟩
  simp only [ordinate]
  linear_combination g

theorem Family.exclusive (a : Family f V u z) (h : Grid q p f) {i j} {L : P × P}
    (hi : i∈stripe f V L) (hj : j∈stripe f V L)
    (eq : cell q (f i)=cell q (f j)) (ne : i≠j) :
    stripe f V L ⊆ {i,j} := by
  have gu (k) (hk : k∈stripe f V L) := a k (mem_filter.mp hk).1
  intro k hk
  by_contra no
  simp only [mem_insert,mem_singleton,not_or] at no
  apply h.avoid i j k ne (Ne.symm no.1) (Ne.symm no.2)
  · apply restore ((gu _ hj).1.trans (gu _ hi).1.symm) ((gu _ hk).1.trans (gu _ hi).1.symm)
    rw [eq]
    simp [det]
  exact restore ((gu _ hj).2.trans (gu _ hi).2.symm) ((gu _ hk).2.trans (gu _ hi).2.symm)
    (aligned hi hj hk)

#print axioms Family.exclusive
end Torus.Strips
