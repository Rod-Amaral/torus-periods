import TorusFiveMixForm
namespace Torus.Mix
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem check_small_divisors (m n:ℕ) (large : 2≤m) (sq : m<n*n)
    (test : (List.range n).all (fun d => decide (d<2 ∨ m%d≠0))=true) : m.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨large,?_⟩
  intro d hd hm dvd
  have t := List.all_eq_true.mp test d (List.mem_range.mpr (hm.trans_lt (Nat.sqrt_lt.mpr sq)))
  exact (of_decide_eq_true t).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd dvd)

theorem power6558 : (exactFormula 6558).factorization 3 = 8 := by
  have H := one_less (a:=1) (r:=2) (c:=1) (p:=1093) (q:=3) (k:=6)
    (by decide) (by decide) (check_small_divisors _ 66 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (by decide) (by decide)
  have h : Nat.Prime 3 := by decide
  rw [pow_one 3,formula_odd_prime 3 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power6558

theorem power117628 : (exactFormula 117628).factorization 7 = 6 := by
  have H := one_less (a:=1) (r:=2) (c:=2) (p:=4201) (q:=7) (k:=4)
    (by decide) (by decide) (check_small_divisors _ 66 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (by decide) (by decide)
  have h : Nat.Prime 7 := by decide
  rw [pow_one 7,formula_odd_prime 7 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power117628

theorem power279772 : (exactFormula 279772).factorization 23 = 4 := by
  have H := one_less (a:=1) (r:=2) (c:=2) (p:=3041) (q:=23) (k:=2)
    (by decide) (by decide) (check_small_divisors _ 66 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (by decide) (by decide)
  have h : Nat.Prime 23 := by decide
  rw [pow_one 23,formula_odd_prime 23 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power279772

theorem power923056 : (exactFormula 923056).factorization 31 = 4 := by
  have H := one_less (a:=1) (r:=2) (c:=4) (p:=1861) (q:=31) (k:=2)
    (by decide) (by decide) (check_small_divisors _ 66 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (by decide) (by decide) (by decide)
  have h : Nat.Prime 31 := by decide
  rw [pow_one 31,formula_odd_prime 31 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power923056
end Torus.Mix
