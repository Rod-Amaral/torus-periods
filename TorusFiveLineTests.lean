import TorusFiveProfile

/-! Midpoint constraints justify the four tests used by the profile checker. -/
namespace Torus.Five.Profile
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem square {n : K → ℕ} (h : Rules n) (s : K) (sn : s ≠ 0) :
    test4 (n (s*0)) (n (s*1)) (n (s*2)) (n (s*3)) = true := by
  have ne (i j : K) (ij : i ≠ j) : s*i ≠ s*j := fun e => ij (mul_left_cancel₀ sn e)
  have bad (i j : K) (ij : i+j ≠ 2*4) : s*i+s*j ≠ 2*(s*4) := by
    intro eq
    apply ij
    apply mul_left_cancel₀ sn
    linear_combination eq
  by_contra no
  simp only [test4,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at no
  have p0 : 0 < n (s*0) := by omega
  have p1 : 0 < n (s*1) := by omega
  have p2 : 0 < n (s*2) := by omega
  have p3 : 0 < n (s*3) := by omega
  rcases (show 2 ≤ n (s*0) ∨ 2 ≤ n (s*3) by omega) with a|a <;>
    rcases (show 2 ≤ n (s*1) ∨ 2 ≤ n (s*2) by omega) with b|b
  · have eq := h.midpoint _ _ _ _ _ (ne 2 3 (by decide)) (ne 2 1 (by decide))
      (ne 3 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide))
      (ne 0 1 (by decide)) (ne 4 2 (by decide)) (ne 4 3 (by decide))
      (ne 4 0 (by decide)) (ne 4 1 (by decide)) p2 p3 a b
    exact bad 0 1 (by decide) eq
  · have eq := h.midpoint _ _ _ _ _ (ne 1 3 (by decide)) (ne 1 2 (by decide))
      (ne 3 2 (by decide)) (ne 0 1 (by decide)) (ne 0 3 (by decide))
      (ne 0 2 (by decide)) (ne 4 1 (by decide)) (ne 4 3 (by decide))
      (ne 4 0 (by decide)) (ne 4 2 (by decide)) p1 p3 a b
    exact bad 0 2 (by decide) eq
  · have eq := h.midpoint _ _ _ _ _ (ne 0 2 (by decide)) (ne 0 1 (by decide))
      (ne 2 1 (by decide)) (ne 3 0 (by decide)) (ne 3 2 (by decide))
      (ne 3 1 (by decide)) (ne 4 0 (by decide)) (ne 4 2 (by decide))
      (ne 4 3 (by decide)) (ne 4 1 (by decide)) p0 p2 a b
    exact bad 3 1 (by decide) eq
  · have eq := h.midpoint _ _ _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide))
      (ne 1 2 (by decide)) (ne 3 0 (by decide)) (ne 3 1 (by decide))
      (ne 3 2 (by decide)) (ne 4 0 (by decide)) (ne 4 1 (by decide))
      (ne 4 3 (by decide)) (ne 4 2 (by decide)) p0 p1 a b
    exact bad 3 2 (by decide) eq

variable {f : K → Row}

def Fits (f : K → Row) :=
  ∀ s : K, s ≠ 0 → ∀ t : K, Rules (fun i => weight (f i) (s*i+t))

theorem test_mul (h : Fits f) (z : f 0 = 0) (u : K) (nu : u ≠ 0) :
    test (f (u*1)) (f (u*2)) (f (u*3)) = true := by
  unfold test
  apply List.all_eq_true.mpr
  intro s hs
  have nz : s ≠ 0 := by
    intro e
    rw [e] at hs
    exact (by decide : (0:K) ∉ ([1,2,3,4]:List K)) hs
  apply List.all_eq_true.mpr
  intro t _
  have g := square (h (s/u) (div_ne_zero nz nu) t) u nu
  have e (i : K) : s/u*(u*i) = s*i := by rw [← mul_assoc,div_mul_cancel₀ _ nu]
  rw [e,e,e,e,mul_zero,mul_zero,zero_add,z,mul_one s] at g
  exact g

theorem list (h : Fits f) (z : f 0=0) :
    code (f 1) (f 2) (f 3) (f 4) ∈ accepted := by
  apply check
  · simpa only [one_mul] using test_mul h z 1 one_ne_zero
  · simpa only [mul_one,show (2:K)*2=4 by decide,show (2:K)*3=1 by decide] using
      test_mul h z 2 (by decide)
  · simpa only [mul_one,show (3:K)*2=1 by decide,show (3:K)*3=4 by decide] using
      test_mul h z 3 (by decide)
  simpa only [mul_one,show (4:K)*2=3 by decide,show (4:K)*3=2 by decide] using
    test_mul h z 4 (by decide)

#print axioms list
end Torus.Five.Profile
