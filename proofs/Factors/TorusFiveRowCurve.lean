import TorusFiveRowTangent
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

structure Curve (f : F → F) (a b c : F) : Prop where
  pt : ∀ i∈regular f, f i = a*i^2+b*i+c
  tan : ∀ i∈regular f, absent f i = {2*a*i+b}

theorem Oblique.curve (h : Oblique f) (odd : 2<p) (many : 2≤(regular f).card) :
    ∃ a b c, Curve f a b c := by
  obtain ⟨t,ht⟩ := h.tangents
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp many
  let a := (t v-t u)/(2*(v-u))
  let b := t u-2*a*u
  let c := f u-a*u^2-b*u
  have div : a*(2*(v-u))=t v-t u :=
    div_mul_cancel₀ _ (mul_ne_zero (two_ne odd) (sub_ne_zero.mpr ne.symm))
  have affine (x) (hx : x∈regular f) : t x=2*a*x+b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne.symm)
    dsimp only [b]
    linear_combination h.chords ht hv hx + h.chords ht hu hv - h.chords ht hu hx - (x-u)*div
  refine ⟨a,b,c,?_,fun i hi => by rw [ht i hi,affine i hi]⟩
  intro i hi
  have k := h.chords ht hu hi
  rw [affine u hu,affine i hi] at k
  apply mul_left_cancel₀ (two_ne odd)
  dsimp only [c]
  linear_combination k

theorem absent_misses (f : F→F) (ne : x≠y) : slope f x y∉absent f x :=
  fun e => (mem_sdiff.mp e).2 (mem_image_of_mem _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩))

variable {a b c : ZMod p}

theorem Curve.leading (v : Curve f a b c) (many : 2≤(regular f).card) : a≠0 := by
  obtain ⟨u,hu,w,hw,ne⟩ := one_lt_card.mp many
  intro z
  apply absent_misses f ne
  rw [v.tan u hu,mem_singleton,slope,div_eq_iff (sub_ne_zero.mpr ne.symm),v.pt w hw,
    v.pt u hu,z]
  ring

theorem Curve.equation (v : Curve f a b c) (h : Oblique f) (hx : x∉regular f)
    (hy : y∈regular f) :
    factors f x (slope f x y) = (2*a*y+b-slope f x y)*(slope f x y)^defects f x := by
  have ne : x≠y := by rintro rfl;contradiction
  have diff : f y≠f x := by
    intro e
    have same : Square.part f x = Square.part f y := by ext;simp [e]
    apply hx
    rw [regular_iff,rowSize,same]
    exact regular_iff.mp hy
  exact h.reciprocal hy (v.tan _ hy) ne (Or.inr (div_ne_zero (sub_ne_zero.mpr diff)
    (sub_ne_zero.mpr ne.symm)))

#print axioms Oblique.curve
#print axioms Curve.equation
end Torus.RowGraph
