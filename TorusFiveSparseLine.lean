import TorusFiveTest

/-! Any line meeting at least three columns contains at most six points. -/
namespace Torus.Five.Profile.Test
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {m : K → ℕ} {u : K → K}

theorem four_sum (h : Rules m) {a b c d : K}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (pa : 0 < m a) (pb : 0 < m b) (pc : 0 < m c) (pd : 0 < m d) :
    m a + m b + m c + m d ≤ 6 := by
  have x := h.four a b c d ab ac ad bc bd cd pa
  have y := h.four b a c d ab.symm bc bd ac ad cd pb
  have z := h.four c a b d ac.symm bc.symm cd ab ad bd pc
  have w := h.four d a b c ad.symm bd.symm cd.symm ab ac bc pd
  omega

set_option maxHeartbeats 1500000 in
theorem sparse_line (h : Rules m) (inj : Function.Injective u) :
    sparse (m (u 0)) (m (u 1)) (m (u 2)) (m (u 3)) (m (u 4)) = true := by
  simp only [sparse,Bool.or_eq_true,decide_eq_true_eq]
  have ne (i j : K) (ij : i ≠ j) : u i ≠ u j := inj.ne ij
  have split (i : K) : (m (u i)=0 ∧ pos (m (u i))=0) ∨ (0 < m (u i) ∧ pos (m (u i))=1) := by
    by_cases e : m (u i)=0
    · exact Or.inl ⟨e,by simp [pos,e]⟩
    exact Or.inr ⟨Nat.pos_of_ne_zero e,by simp [pos,e]⟩
  rcases split 0 with ⟨h0,s0⟩|⟨h0,s0⟩
  all_goals rcases split 1 with ⟨h1,s1⟩|⟨h1,s1⟩
  all_goals rcases split 2 with ⟨h2,s2⟩|⟨h2,s2⟩
  all_goals rcases split 3 with ⟨h3,s3⟩|⟨h3,s3⟩
  all_goals rcases split 4 with ⟨h4,s4⟩|⟨h4,s4⟩
  · right;omega
  · right;omega
  · right;omega
  · right;omega
  · right;omega
  · right;omega
  · right;omega
  · left
    have := h.three _ _ _ (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide)) h2 h3 h4
    omega
  · right;omega
  · right;omega
  · right;omega
  · left
    have := h.three _ _ _ (ne 1 3 (by decide)) (ne 1 4 (by decide)) (ne 3 4 (by decide)) h1 h3 h4
    omega
  · right;omega
  · left
    have := h.three _ _ _ (ne 1 2 (by decide)) (ne 1 4 (by decide)) (ne 2 4 (by decide)) h1 h2 h4
    omega
  · left
    have := h.three _ _ _ (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide)) h1 h2 h3
    omega
  · left
    have := four_sum h (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide)) (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide)) h1 h2 h3 h4
    omega
  · right;omega
  · right;omega
  · right;omega
  · left
    have := h.three _ _ _ (ne 0 3 (by decide)) (ne 0 4 (by decide)) (ne 3 4 (by decide)) h0 h3 h4
    omega
  · right;omega
  · left
    have := h.three _ _ _ (ne 0 2 (by decide)) (ne 0 4 (by decide)) (ne 2 4 (by decide)) h0 h2 h4
    omega
  · left
    have := h.three _ _ _ (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 2 3 (by decide)) h0 h2 h3
    omega
  · left
    have := four_sum h (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 0 4 (by decide)) (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide)) h0 h2 h3 h4
    omega
  · right;omega
  · left
    have := h.three _ _ _ (ne 0 1 (by decide)) (ne 0 4 (by decide)) (ne 1 4 (by decide)) h0 h1 h4
    omega
  · left
    have := h.three _ _ _ (ne 0 1 (by decide)) (ne 0 3 (by decide)) (ne 1 3 (by decide)) h0 h1 h3
    omega
  · left
    have := four_sum h (ne 0 1 (by decide)) (ne 0 3 (by decide)) (ne 0 4 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide)) (ne 3 4 (by decide)) h0 h1 h3 h4
    omega
  · left
    have := h.three _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide)) h0 h1 h2
    omega
  · left
    have := four_sum h (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 4 (by decide)) (ne 1 2 (by decide)) (ne 1 4 (by decide)) (ne 2 4 (by decide)) h0 h1 h2 h4
    omega
  · left
    have := four_sum h (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide)) h0 h1 h2 h3
    omega
  · left
    have c0 := h.single _ _ _ _ _ (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide)) (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide))
      (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 0 4 (by decide)) h1 h2 h3 h4
    have c1 := h.single _ _ _ _ _ (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 0 4 (by decide)) (ne 2 3 (by decide)) (ne 2 4 (by decide)) (ne 3 4 (by decide))
      (ne 1 0 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide)) h0 h2 h3 h4
    have c2 := h.single _ _ _ _ _ (ne 0 1 (by decide)) (ne 0 3 (by decide)) (ne 0 4 (by decide)) (ne 1 3 (by decide)) (ne 1 4 (by decide)) (ne 3 4 (by decide))
      (ne 2 0 (by decide)) (ne 2 1 (by decide)) (ne 2 3 (by decide)) (ne 2 4 (by decide)) h0 h1 h3 h4
    have c3 := h.single _ _ _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 4 (by decide)) (ne 1 2 (by decide)) (ne 1 4 (by decide)) (ne 2 4 (by decide))
      (ne 3 0 (by decide)) (ne 3 1 (by decide)) (ne 3 2 (by decide)) (ne 3 4 (by decide)) h0 h1 h2 h4
    have c4 := h.single _ _ _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide)) (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide))
      (ne 4 0 (by decide)) (ne 4 1 (by decide)) (ne 4 2 (by decide)) (ne 4 3 (by decide)) h0 h1 h2 h3
    omega

#print axioms sparse_line
end Torus.Five.Profile.Test
