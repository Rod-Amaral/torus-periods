import TorusExactArithmetic
import TorusTransition
import TorusOverlap

/-!
# Exact least periods at two-prime widths

These are unconditional applications of the arc, label and period arguments.
The only hypotheses are primality and the numerical ranges in Theorem 2.
-/

namespace Torus

/-- K is the least exponent k for which qᵏp permits q(p+1) points. -/
theorem sharp_threshold (q p : ℕ) (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) (k : ℕ) :
    tau (q*p) (q^k*p) = q*(p+1) ↔
      Nat.clog q (p+1) + (if q = 2 then 0 else 1) ≤ k := by
  have hp2 : 2 < p := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) q
    omega
  simpa only [cost, show 2*1-2 = 0 by decide, show 3*1-2 = 1 by decide] using
    transition q p hq hp range (overlap hp hp2) k

/-- Theorem 2, both branches. IsLeast asserts periodicity for all positive
heights and minimality amongst all positive periods. -/
theorem exact_period (q p : ℕ) (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) :
    IsLeast {M | IsPeriod (q*p) M}
      (q^(Nat.clog q (p+1) + (if q = 2 then 0 else 1)) * p^2) := by
  have hlt : 2*q < p := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) q
    omega
  exact exact_of_transition q p hq hp hlt (sharp_threshold q p hq hp range)

/-- A positive shift preserves the largest possible size of a set of
distinct grid points at every positive height. -/
def SetPeriod (m M : ℕ) : Prop :=
  0 < M ∧ ∀ n : ℕ, 0 < n → ∃ t,
    IsGreatest {k | HasSet m n k} t ∧ IsGreatest {k | HasSet m (n+M) k} t

theorem setPeriod_iff {m M : ℕ} (hm : 1 < m) : SetPeriod m M ↔ IsPeriod m M := by
  constructor
  · rintro ⟨pos,h⟩
    refine ⟨pos, fun n hn => ?_⟩
    obtain ⟨t,a,b⟩ := h n hn
    exact ((tau_isGreatest hm (Nat.add_pos_left hn M)).unique b).trans
      (a.unique (tau_isGreatest hm hn))
  · rintro ⟨pos,h⟩
    refine ⟨pos, fun n hn => ⟨tau m n, tau_isGreatest hm hn, ?_⟩⟩
    rw [← h n hn]
    exact tau_isGreatest hm (Nat.add_pos_left hn M)

/-- The same theorem with no reference to the auxiliary list maximum. -/
theorem exact_set_period (q p : ℕ) (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) :
    IsLeast {M | SetPeriod (q*p) M}
      (q^(Nat.clog q (p+1) + (if q = 2 then 0 else 1)) * p^2) := by
  have hm := hq.one_lt.trans_le (Nat.le_mul_of_pos_right q hp.pos)
  simp only [setPeriod_iff hm]
  exact exact_period q p hq hp range

theorem width58 : IsLeast {M | SetPeriod 58 M} 26912 := by
  have e := exact_set_period 2 29 (by decide) (by decide) (by decide)
  have h : Nat.clog 2 (29+1) = 5 := by decide
  rw [h] at e
  exact e

theorem width669 : IsLeast {M | SetPeriod 669 M} 36252441 := by
  have e := exact_set_period 3 223 (by decide) (by decide +kernel) (by decide)
  have h : Nat.clog 3 (223+1) = 5 := by decide
  rw [h] at e
  exact e

#print axioms sharp_threshold
#print axioms exact_period
#print axioms exact_set_period
#print axioms width58
#print axioms width669
end Torus
