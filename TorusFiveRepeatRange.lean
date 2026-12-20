import TorusLinearPrime

/-! A sharper binary range from the repeated-slice calculation. -/
namespace Torus
variable {a p k M : ℕ}

theorem binary_cost (ha : 0 < a) (big : 17 ≤ p) :
    (exactFormula (2^a)).factorization 2 + (Nat.clog 2 (p+1)-1) =
      2*a-2+Nat.clog 2 (p+1) := by
  rw [formula_binary a ha,Nat.factorization_pow_self Nat.prime_two]
  have pos : 1 ≤ Nat.clog 2 (p+1) := by
    have := Nat.le_pow_clog Nat.prime_two.one_lt (p+1)
    by_contra! h
    rw [show Nat.clog 2 (p+1) = 0 by omega,pow_zero] at this
    omega
  omega

theorem binary_plane (ha : 0 < a) (hp : p.Prime) (big : 17 ≤ p) :
    tau (2^a*p) (2^k*p) = 2^a*(p+1) ↔ 2*a-2+Nat.clog 2 (p+1) ≤ k := by
  rw [← binary_cost ha big]
  exact Linear.sharp Nat.prime_two ha hp (.inl ⟨rfl,big⟩) k

theorem binary_lower (ha : 0 < a) (hp : p.Prime) (big : 17 ≤ p) :
    2*a-2+Nat.clog 2 (p+1) ≤ (exactFormula (2^a*p)).factorization 2 := by
  rw [← binary_cost ha big]
  exact Linear.lower Nat.prime_two ha hp (.inl ⟨rfl,big⟩)

theorem formula_binary_prime (ha : 0 < a) (hp : p.Prime) (big : 17 ≤ p)
    (room : 2*2^a < p) :
    exactFormula (2^a*p) = 2^(2*a-2+Nat.clog 2 (p+1))*p^2 := by
  have eq : exactFormula (2^a*p) = exactFormula (2^a) * 2^(Nat.clog 2 (p+1)-1) * p^2 := by
    exact Linear.formula Nat.prime_two ha hp (.inl ⟨rfl,big⟩) room
  have cost := binary_cost ha big
  rw [formula_binary a ha,Nat.factorization_pow_self Nat.prime_two] at cost
  rw [eq,formula_binary a ha,← pow_add,cost]

theorem binary_prime_iff (ha : 0 < a) (hp : p.Prime) (big : 17 ≤ p)
    (room : 2*2^a < p) :
    SetPeriod (2^a*p) M ↔ 0 < M ∧ (2^(2*a-2+Nat.clog 2 (p+1))*p^2) ∣ M := by
  have hm := (Nat.one_lt_pow ha.ne' Nat.prime_two.one_lt).trans_le
    (Nat.le_mul_of_pos_right (2^a) hp.pos)
  rw [period_iff_formula_dvd hm, formula_binary_prime ha hp big room]

theorem width68 : exactFormula 68 = 36992 :=
  formula_binary_prime (a:=2) (p:=17) (by decide) (by decide) (by decide) (by decide)

theorem width76 : exactFormula 76 = 46208 :=
  formula_binary_prime (a:=2) (p:=19) (by decide) (by decide) (by decide) (by decide)

theorem width92 : exactFormula 92 = 67712 :=
  formula_binary_prime (a:=2) (p:=23) (by decide) (by decide) (by decide) (by decide)

theorem width136 : exactFormula 136 = 147968 :=
  formula_binary_prime (a:=3) (p:=17) (by decide) (by decide) (by decide) (by decide)

theorem width152 : exactFormula 152 = 184832 :=
  formula_binary_prime (a:=3) (p:=19) (by decide) (by decide) (by decide) (by decide)

theorem width184 : exactFormula 184 = 270848 :=
  formula_binary_prime (a:=3) (p:=23) (by decide) (by decide) (by decide) (by decide)

#print axioms binary_plane
#print axioms binary_lower
#print axioms formula_binary_prime
#print axioms binary_prime_iff
#print axioms width184
end Torus
