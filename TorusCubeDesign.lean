import TorusCubeArc

/-! Two halves of the digit set, with compatible missing directions. -/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

structure Design (p : ℕ) [Fact p.Prime] where
  A : ZMod p → ZMod p
  B : ZMod p → ZMod p
  c : ZMod p
  binary : ∀ x, A x = 0 ∨ A x = 1
  sep : ∀ x y, c - A x - A y ≠ 0
  half : ∀ t, Arc (fun x => A x = t) (c-t) B

theorem design (hp : 7 ≤ p) : Nonempty (Design p) := by
  classical
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (odd_char hp)
  obtain ⟨c,c0,c1,c2,hlarge⟩ := large_holes hp d
  have hsmall := small_holes hp (sub_ne_zero.mpr c1) (fun h => c2 (by linear_combination h))
  let D (x : F) := IsSquare (x^2-d)
  obtain ⟨f,hf⟩ := conic_arc hp (ns_ne hd) hd (fun x => ¬D x)
    (fun _ hx => ns_mul hp hd hx) hlarge
  obtain ⟨g,hg⟩ := conic_arc hp one_ne_zero hd D (fun _ h => by rw [one_mul]; exact h) hsmall
  let A (x : F) := if D x then (1:F) else 0
  let B (x : F) := if D x then g x else f x
  have bin (x : F) : A x = 0 ∨ A x = 1 := by unfold A; split <;> simp
  refine ⟨⟨A,B,c,bin,?_,?_⟩⟩
  · intro x y he
    rcases bin x with h|h <;> rcases bin y with k|k <;> rw [h,k] at he
    · exact c0 (by simpa using he)
    · exact c1 (by linear_combination he)
    · exact c1 (by linear_combination he)
    · exact c2 (by linear_combination he)
  · intro t
    have low (x : F) (h : A x = 0) : ¬ D x := by simpa [A] using h
    have high (x : F) (h : A x = 1) : D x := by simpa [A] using h
    constructor
    · intro x y hx hy xy u hu
      rcases bin x with h|h
      · rw [← hx,h,sub_zero] at hu
        rw [← hx,h] at hy
        simpa only [B,ite_eq_right (low x h),ite_eq_right (low y hy)] using hf.1 x y (low _ h) (low _ hy) xy u hu
      · rw [← hx,h] at hu hy
        simpa only [B,ite_eq_left (high x h),ite_eq_left (high y hy)] using hg.1 x y (high _ h) (high _ hy) xy u hu
    · intro x y z hx hy hz xy xz yz
      rcases bin x with h|h
      · rw [← hx,h] at hy hz
        simpa only [B,ite_eq_right (low x h),ite_eq_right (low y hy),ite_eq_right (low z hz)] using
          hf.2 x y z (low _ h) (low _ hy) (low _ hz) xy xz yz
      · rw [← hx,h] at hy hz
        simpa only [B,ite_eq_left (high x h),ite_eq_left (high y hy),ite_eq_left (high z hz)] using
          hg.2 x y z (high _ h) (high _ hy) (high _ hz) xy xz yz

namespace Design
variable (D : Design p) {x y z : ZMod p}

theorem separate (xy : x ≠ y) (eq : D.A x = D.A y) : D.B y - D.B x ≠ 0 := by
  simpa only [zero_mul] using (D.half _).1 x y eq rfl xy 0 (.inl rfl)

theorem avoid (xy : x ≠ y) (eq : D.A x = D.A y) (z : F) :
    D.B y - D.B x ≠ (D.c - D.A x - D.A z)*(y-x) := by
  apply (D.half _).1 x y rfl eq.symm xy
  rcases D.binary z with h|h
  · exact .inr (.inl (by rw [h,sub_zero]))
  · exact .inr (.inr (by rw [h]))

theorem flat_first (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h : (y-x)*(D.A z-D.A x) = (z-x)*(D.A y-D.A x)) :
    D.A x = D.A y ∧ D.A x = D.A z := by
  by_cases a : D.A x = D.A y
  · rw [← a,sub_self,mul_zero] at h
    exact ⟨a,(sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr xy.symm))).symm⟩
  have ay := sub_ne_zero.mpr (Ne.symm a)
  by_cases b : D.A x = D.A z
  · rw [← b,sub_self,mul_zero] at h
    exact (mul_ne_zero (sub_ne_zero.mpr xz.symm) ay h.symm).elim
  have c : D.A y = D.A z := by
    rcases D.binary x with i|i <;> rcases D.binary y with j|j <;>
      rcases D.binary z with k|k <;> simp_all
  rw [← c] at h
  exact (yz (sub_left_inj.mp (mul_right_cancel₀ ay h))).elim

end Design
#print axioms design
end Torus.Cube
