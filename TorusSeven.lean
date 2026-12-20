import TorusSevenGraph

/-!
At 7, a pair of input digits costs five output digits in a repeated code.
This gives a shorter period for every width divisible by 343.
-/
namespace Torus

theorem seven_amplifies {r a : ℕ} (hr : 0 < r) (ha : 0 < a) (co : r.Coprime 7) :
    Amplifies r 7 a (Nat.clog 7 (2*r) + Seven.need a) := by
  intro s hd
  have hp : Nat.Prime 7 := by decide
  exact Seven.product r s a _ (Nat.clog 7 (2*r)) ha hr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos r))
    (divisor_coprime hp co hd)
    ((tau_bound r s).trans (Nat.le_pow_clog hp.one_lt _)) le_rfl

theorem seven_clip {r a L : ℕ} (hr : 0 < r) (ha : 0 < a) (co : r.Coprime 7)
    (hL : SetPeriod (r*7^a) L) :
    SetPeriod (r*7^a) (ordCompl[7] L * 7^(Nat.clog 7 (2*r)+Seven.need a)) := by
  have hm := (Nat.one_lt_pow ha.ne' (by decide : 1 < 7)).trans_le
    (Nat.le_mul_of_pos_left _ hr)
  exact (setPeriod_iff hm).mpr
    ((seven_amplifies hr ha co).clip (by decide) hr co hm ((setPeriod_iff hm).mp hL))

theorem seven_period (a : ℕ) (ha : 0 < a) : SetPeriod (7^a) (7^(5*a/2)) := by
  have hp : Nat.Prime 7 := by decide
  have hm := Nat.one_lt_pow ha.ne' hp.one_lt
  have ht : SetPeriod (1*7^a) (period (7^a)) := by
    rw [one_mul,setPeriod_iff hm]
    exact ⟨period_pos _,fun n hn => periodic _ n hm hn⟩
  have h := seven_clip Nat.one_pos ha (by decide) ht
  rw [one_mul,period,Nat.primeFactors_prime_pow ha.ne' hp,Finset.prod_singleton,
    Nat.ordCompl_self_pow hp, one_mul,mul_one,Nat.clog_eq_one le_rfl (by decide : 2 ≤ 7),
    show 1+Seven.need a = 5*a/2 by unfold Seven.need; omega] at h
  exact h

theorem seven_shorter (a : ℕ) (ha : 3 ≤ a) : 7^(5*a/2) < period (7^a) := by
  have hp : Nat.Prime 7 := by decide
  rw [period,Nat.primeFactors_prime_pow (by omega : a ≠ 0) hp, Finset.prod_singleton,
    threshold,Nat.ordCompl_self_pow hp,mul_one,Nat.clog_eq_one le_rfl (by decide : 2 ≤ 7),
    cost,Nat.factorization_pow_self hp,ite_eq_right (by decide : 7 ≠ 2)]
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)

theorem width343_period : SetPeriod 343 823543 := seven_period 3 (by decide)

theorem width343_options : exactFormula 343 = 117649 ∨ exactFormula 343 = 823543 := by
  have hm : 1 < 343 := by decide
  obtain ⟨h,least⟩ := all_widths _ hm
  have hd : exactFormula 343 ∣ 7^7 := least _ width343_period
  obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hd
  have h7 : 7 ∈ (343:ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩
  have le := component_lower hm ((setPeriod_iff hm).mp h.1) h7
  change floorExp 7 ((7^3:ℕ).factorization 7) ≤ _ at le
  rw [e,Nat.factorization_pow_self (by decide : Nat.Prime 7),
    Nat.factorization_pow_self (by decide : Nat.Prime 7)] at le
  change 6 ≤ j at le
  rcases (show j = 6 ∨ j = 7 by omega) with rfl|rfl <;> rw [e] <;> decide

#print axioms seven_clip
#print axioms seven_period
#print axioms seven_shorter
#print axioms width343_options
end Torus
