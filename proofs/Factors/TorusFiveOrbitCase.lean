import TorusFiveOrbitPeriod
namespace Torus.Bridge

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem check_small_divisors (m n:ℕ) (large : 2≤m) (sq : m<n*n)
    (test : (List.range n).all (fun d => decide (d<2 ∨ m%d≠0))=true) : m.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨large,?_⟩
  intro d hd hm dvd
  have t := List.all_eq_true.mp test d (List.mem_range.mpr (hm.trans_lt (Nat.sqrt_lt.mpr sq)))
  exact (of_decide_eq_true t).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd dvd)

theorem width3230994691 :
    IsLeast {M | SetPeriod 3230994691 M} 419587857782608565037833 ∧
    ∀ M, SetPeriod 3230994691 M → 419587857782608565037833 ∣ M := by
  have g := semiprime_least (q:=40193) (p:=80387)
    (check_small_divisors _ 201 (by decide) (by decide) (by decide))
    (check_small_divisors _ 284 (by decide) (by decide) (by decide)) (by decide) (by decide)
  rw [show prediction 40193 80387=419587857782608565037833 by decide] at g
  exact g

#print axioms width3230994691
end Torus.Bridge
