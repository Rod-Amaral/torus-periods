import TorusFiveParabolaQuadratic

namespace Torus.Parabola
open Finset
variable {p : ℕ} [Fact p.Prime] {f : ZMod p → ZMod p}
local notation "F" => ZMod p

theorem coordinates (odd : 2<p) (arc : Arc (graph f)) (O : XY p) (hO : O∈graph f) :
    ∃ C : Chart (graph f), C.O=O := by
  obtain ⟨a,b,c,na,eq⟩ := quadratic odd arc
  let Y (x : XY p) := (x.2-b*x.1-c)/a
  refine ⟨⟨O,hO,fun _ => 1,Prod.fst,Y,Prod.fst,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro _ _ _;exact one_ne_zero
  · intro _ _ _;rw [one_mul]
  · intro x hx _
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    simp only [pt,Y,one_mul,eq r]
    field_simp
    ring
  · intro x hx _ y hy _ h
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hy
    exact congrArg (pt f) h
  · rintro l ⟨u,v,w,hl⟩
    refine ⟨w+v*c,u+b*v,v*a,?_⟩
    intro x
    rw [hl]
    unfold Y
    field_simp
    ring
  intro x out he
  apply out
  apply mem_image.mpr
  refine ⟨x.1,mem_univ _,Prod.ext rfl ?_⟩
  rw [sub_eq_zero,one_mul] at he
  unfold Y at he
  have v := (eq_div_iff na).mp he
  change f x.1=x.2
  rw [eq]
  linear_combination v

#print axioms coordinates
end Torus.Parabola
