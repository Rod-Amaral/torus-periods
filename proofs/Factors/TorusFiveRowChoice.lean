import TorusFiveRowForms
namespace Torus.RowGraph
open Finset Torus.Tree
variable {I : Type} {t : ℕ}
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}


theorem Oblique.choice (h : Oblique f) (odd : 2<p) (heavy : 2<t) (r : sizeClass f t) :
    ∃ x y : F, f x=r ∧ f y=r ∧
    form (absent f x) (y-x) (f y-f x)+form (absent f y) (y-x) (f y-f x)≠0 := by
  let S := univ.filter (fun i => f i=(r:F))
  have card : S.card=t := (mem_filter.mp r.property).2
  have eq {i : F} (hi : i∈S) : f i=r := (mem_filter.mp hi).2
  have count {i : F} (hi : i∈S) : rowSize f i=t := by
    change mass f (f i)=t
    rw [eq hi]
    exact card
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (lt_of_lt_of_eq heavy card.symm)
  by_contra! no
  have cancel {u v} (hu : u∈S) (hv : v∈S) (ne : u≠v) :
      factors f u 0+factors f v 0=0 := by
    have g := no u v (eq hu) (eq hv)
    have z : slope f u v=0 := by rw [slope,eq hu,eq hv,sub_self,zero_div]
    rw [form_eq f _ ne,form_eq f _ ne,z,h.missing_size,h.missing_size,defects,defects,
      count hu,count hv,←add_mul] at g
    exact (mul_eq_zero.mp g).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr ne.symm))
  apply h.nonzero (x:=i) (mt regular_iff.mp (by rw [count hi]; omega))
  apply mul_left_cancel₀ (two_ne odd)
  linear_combination cancel hi hj ij + cancel hi hk ik - cancel hj hk jk

theorem absent_class (h : Oblique f) (heavy : 2<t) {r : sizeClass f t} (eq : f x=r) :
    (absent f x).card+1=t := by
  have cnt : rowSize f x=t := by
    change mass f (f x)=t
    rw [eq]
    exact (mem_filter.mp r.property).2
  rw [h.missing_size,defects,cnt]
  omega

#print axioms Oblique.choice
end Torus.RowGraph
