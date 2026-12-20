import TorusFiveBinaryExact

/-! Witnesses at heights 12 and 36, and the two amplification tests. -/
namespace Torus.BinaryCases.Six

theorem cap12 : HasCap 6 12 8 :=
  cert (T:=#[(0,0),(0,1),(1,0),(1,1),(2,3),(2,10),(5,3),(5,10)]) (b:=2) (by decide +kernel)

theorem cap36 : HasCap 6 36 12 :=
  cert (T:=#[(0,0),(0,1),(1,0),(1,1),(2,3),(2,10),(4,12),(4,13),(5,3),(5,10),(3,12),(3,13)]) (b:=6) (by decide +kernel)

theorem base2 : tau 2 2 = 4 := by
  apply le_antisymm (tau_bound _ _)
  apply le_tau (by decide)
  exact cert (T:=#[(0,0),(0,1),(1,0),(1,1)]) (b:=1) (by decide +kernel)

theorem base3 : tau 3 9 = 6 := by
  apply le_antisymm (tau_bound _ _)
  apply le_tau (by decide)
  exact cert (T:=#[(0,0),(0,1),(1,3),(1,4),(2,3),(2,4)]) (b:=3) (by decide +kernel)

theorem period3 : period 3 = 9 := by
  have hp : Nat.Prime 3 := by decide
  rw [period,hp.primeFactors,Finset.prod_singleton,threshold,hp.factorization_self]
  decide

theorem period2 : period 2 = 2 := by
  rw [period,Nat.prime_two.primeFactors,Finset.prod_singleton,threshold,
    Nat.prime_two.factorization_self]
  decide

theorem amp2 : Amplifies 3 2 1 2 := by
  intro s hs
  rw [period3] at hs
  have div : s ∣ 3^2 := (Nat.mem_divisors.mp hs).1
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp div
  subst s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · have full : tau (2^1) (2^2) = 2*2^1 :=
      le_antisymm (tau_bound _ _) (base2.symm.le.trans (mono_height (by decide : 1 < 2)
        (by decide) (by decide : 2 ∣ 2^2)))
    exact Transfer.product 3 1 1 2 0 (by decide) (by decide) (by decide) (by decide)
      (by rw [one_column (by decide : 0 < 3)];decide) full
  · have ub : tau 6 12 ≤ 2*tau 3 3 :=
      amplify_bound Nat.prime_two (by decide : 0 < 3) (by decide : 0 < 3) (by decide) 1 2
    have pe : tau 3 3 = 4 := plane 3 (by decide) (by decide)
    exact le_antisymm ub (by change 2*tau 3 3 ≤ tau 6 12; rw [pe]; exact le_tau (by decide) cap12)
  · have ub : tau 6 36 ≤ 2*tau 3 9 :=
      amplify_bound Nat.prime_two (by decide : 0 < 3) (by decide : 0 < 9) (by decide) 1 2
    exact le_antisymm ub (by change 2*tau 3 9 ≤ tau 6 36; rw [base3]; exact le_tau (by decide) cap36)

theorem amp3 : Amplifies 2 3 1 3 :=
  amplifies_ceiling (by decide) (by decide) (by decide) (by decide)

#print axioms amp2
#print axioms amp3
end Torus.BinaryCases.Six
