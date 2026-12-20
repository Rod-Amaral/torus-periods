import TorusFiveSound
import TorusFiveTripleBound

/-! Transforming the rows and the values by affine bijections. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {A D : K}

noncomputable def shift (b d : K) (nz : d ≠ 0) : K ≃ K := Equiv.ofBijective
  (fun i => b+d*i) (Finite.injective_iff_bijective.mp
    (fun _ _ h => mul_left_cancel₀ nz (add_left_cancel h)))

theorem permute {m : K → ℕ} (h : Rules m) (b : K) (dn : D ≠ 0) :
    Rules (fun i => m (b+D*i)) := by
  have ne {i j : K} (ij : i ≠ j) : b+D*i ≠ b+D*j := (shift b D dn).injective.ne ij
  constructor
  · intro i;exact h.bound _
  · intro i j k a c d;exact h.three _ _ _ (ne a) (ne c) (ne d)
  · intro i j k l a c d e g r;exact h.four _ _ _ _ (ne a) (ne c) (ne d) (ne e) (ne g) (ne r)
  · intro i j k l a c d e g r;exact h.two _ _ _ _ (ne a) (ne c) (ne d) (ne e) (ne g) (ne r)
  · intro i j v u w a c d e g r p q l t x y U V
    have eq := h.midpoint _ _ _ _ _ (ne a) (ne c) (ne d) (ne e) (ne g) (ne r)
      (ne p) (ne q) (ne l) (ne t) x y U V
    apply mul_left_cancel₀ dn
    linear_combination eq
  intro i j k l u a c d e g r p q w t
  exact h.single _ _ _ _ _ (ne a) (ne c) (ne d) (ne e) (ne g) (ne r)
    (ne p) (ne q) (ne w) (ne t)

def paint (f : K → K) (c A k : K) := (f k-c)/A

theorem clean (h : Clean f) (c : K) (an : A ≠ 0) : Clean (paint f c A) := by
  intro k i j x y e
  unfold paint at x y e
  apply h k i j (fun q => x (by rw [q])) (fun q => y (by rw [q]))
  field_simp at e
  linear_combination e

theorem fiber_paint (f : K → K) (c : K) (an : A ≠ 0) (y : K) :
    fiber (paint f c A) y = fiber f (c+A*y) := by
  ext i
  simp only [fiber,mem_filter,mem_univ,true_and,paint,div_eq_iff an]
  constructor <;> intro e <;> linear_combination e

def Counts (f : K → K → K) (s z i : K) := (fiber (f i) (s*i+z)).card

theorem equalize {g : K → K → K} {s : K} (lim : ∀ z, ∑ i, Counts g s z i ≤ 5) :
    ∀ z, ∑ i, Counts g s z i = 5 := by
  have total : ∑ z, ∑ i, Counts g s z i = ∑ _z : K, (5:ℕ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simpa only [Counts,mul_one] using mass (g i) (s*i) 1 one_ne_zero
  exact fun z => (sum_eq_sum_iff_of_le (fun z _ => lim z)).mp total z (mem_univ _)

theorem expandN (a : K → ℕ) : ∑ i, a i = a 0+a 1+a 2+a 3+a 4 := by
  have E : (univ : Finset K) = {0,1,2,3,4} := by decide +kernel
  rw [E,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  omega

#print axioms permute
#print axioms equalize
end Torus.Five.Profile.Test
