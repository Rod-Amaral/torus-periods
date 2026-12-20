import TorusPencilFinite

/-! Two directions missing from a five-point graph force an affine function. -/
namespace Torus.Five
open Finset
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def miss (f : K → K) (s : K) := Function.Injective fun x => f x - s*x

theorem expand (f : K → K) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have E : (univ : Finset K) = {0,1,2,3,4} := by decide +kernel
  rw [E,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  ring

theorem moments (f : K → K) (s : K) (m : miss f s) :
    (∑ i, f i) = 0 ∧ (∑ i, (f i)^2) = 2*s*∑ i, i*f i := by
  let e := Equiv.ofBijective (fun x => f x - s*x) (Finite.injective_iff_bijective.mp m)
  have he : (∑ i, (f i - s*i)) = ∑ i : K, i := e.sum_comp id
  have h2 : (∑ i, (f i - s*i)^2) = ∑ i : K, i^2 := e.sum_comp (fun i => i^2)
  have h0 : (∑ i : K, i) = 0 := by rw [expand];decide +kernel
  have h1 : (∑ i : K, i^2) = 0 := by rw [expand];decide +kernel
  rw [sum_sub_distrib,← mul_sum,h0,mul_zero,sub_zero] at he
  refine ⟨he,?_⟩
  have aux (i : K) : (f i - s*i)^2 = (f i)^2 - (2*s)*(i*f i) + s^2*i^2 := by ring
  simp_rw [aux] at h2
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h1,mul_zero,add_zero] at h2
  exact sub_eq_zero.mp h2

theorem tail (a b c : K) (h1 : a+b+c=0) (h2 : 2*a+3*b+4*c=0)
    (h3 : a^2+b^2+c^2=0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : c = a := by linear_combination h2 - 3*h1
  subst c
  have d : b = -2*a := by linear_combination h1
  subst b
  have z : a^2 = 0 := by
    have h : (6:K) = 1 := by decide
    rw [show a^2+(-2*a)^2+a^2=6*a^2 by ring,h,one_mul] at h3
    exact h3
  have : a = 0 := by
    rw [sq] at z
    exact (mul_eq_zero.mp z).elim id id
  simp [this]

theorem affine {f : K → K} {s t : K} (ms : miss f s) (mt : miss f t) (ne : s ≠ t) :
    ∃ a b : K, ∀ i, f i = a*i+b := by
  let a := f 1-f 0
  let b := f 0
  let g (i) := f i-(a*i+b)
  have aux (r : K) (m : miss f r) : miss g (r-a) := by
    intro x y he
    apply m
    dsimp only [g] at he
    linear_combination he
  obtain ⟨h0,h1⟩ := moments _ _ (aux s ms)
  have h2 := (moments _ _ (aux t mt)).2
  have sq : (∑ i, i*g i) = 0 := by
    apply (mul_eq_zero.mp (show (2*(s-t)) * (∑ i, i*g i) = 0 by
      linear_combination h2 - h1)).resolve_left
    exact mul_ne_zero (by decide) (sub_ne_zero.mpr ne)
  rw [sq,mul_zero] at h1
  have gz : g 0 = 0 := by simp [g,b]
  have go : g 1 = 0 := by unfold g a b;ring
  rw [expand,gz,go,add_zero,zero_add] at h0
  rw [expand,gz,go] at h1 sq
  obtain ⟨g2,g3,g4⟩ := tail (g 2) (g 3) (g 4) h0 (by simpa using sq) (by simpa using h1)
  refine ⟨a,b,?_⟩
  intro i
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
    revert i
    decide +kernel
  apply sub_eq_zero.mp
  change g i = 0
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> assumption

#print axioms affine
end Torus.Five
