import TorusFiveNearRounded
namespace Torus.Near
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem check_small_divisors (m n:ℕ) (large : 2≤m) (sq : m<n*n)
    (test : (List.range n).all (fun d => decide (d<2 ∨ m%d≠0))=true) : m.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨large,?_⟩
  intro d hd hm dvd
  have t := List.all_eq_true.mp test d (List.mem_range.mpr (hm.trans_lt (Nat.sqrt_lt.mpr sq)))
  exact (of_decide_eq_true t).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd dvd)

theorem power117635 : (exactFormula 117635).factorization 7 = 6 := by
  have H := rounded (a:=1) (r:=5) (p:=3361) (q:=7) (k:=4)
    (by decide) (by decide) (check_small_divisors _ 58 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))
    (by unfold Wide loss;decide) (by decide) (by decide) (by decide) (by decide)
  have h : Nat.Prime 7 := by decide
  rw [pow_one 7,formula_odd_prime 7 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power117635

theorem power3418715 : (exactFormula 3418715).factorization 43 = 4 := by
  have H := rounded (a:=1) (r:=5) (p:=15901) (q:=43) (k:=2)
    (by decide) (by decide) (check_small_divisors _ 127 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))
    (by unfold Wide loss;decide) (by decide) (by decide) (by decide) (by decide)
  have h : Nat.Prime 43 := by decide
  rw [pow_one 43,formula_odd_prime 43 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power3418715

theorem power2476061 : (exactFormula 2476061).factorization 19 = 5 := by
  have H := rounded (a:=1) (r:=7) (p:=18617) (q:=19) (k:=3)
    (by decide) (by decide) (check_small_divisors _ 137 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))
    (by unfold Wide loss;decide) (by decide) (by decide) (by decide) (by decide)
  have h : Nat.Prime 19 := by decide
  rw [pow_one 19,formula_odd_prime 19 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power2476061

theorem power69343883 : (exactFormula 69343883).factorization 37 = 5 := by
  have H := rounded (a:=1) (r:=7) (p:=267737) (q:=37) (k:=3)
    (by decide) (by decide) (check_small_divisors _ 518 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide))
    (by unfold Wide loss;decide) (by decide) (by decide) (by decide) (by decide)
  have h : Nat.Prime 37 := by decide
  rw [pow_one 37,formula_odd_prime 37 h (by decide),Nat.factorization_pow_self h] at H
  exact H

#print axioms power69343883

theorem sample_jump (j:ℕ) (large:16807≤tau 16805 (5^j*3361)) :
    tau 16805 (5^j*3361)=16810 :=
  jump (q:=5) (k:=j) (d:=3) (p:=3361) (by decide)
    (check_small_divisors _ 58 (by decide) (by decide) (by decide)) (Or.inr (by decide))
    (by decide) (by unfold Wide loss;decide) (by decide)
    (by change 16810≤tau 16805 (5^j*3361)+3;omega)

#print axioms sample_jump
end Torus.Near
