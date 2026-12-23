import TorusFiveBinaryFamily
import TorusFiveBinaryCeiling
import TorusFiveBinary48
import TorusFiveBinary3456

/-! The two candidate least periods at width 48 and the remaining tests. -/
namespace Torus.BinaryLift
open BinaryCases.Six

theorem period16 : period 16 = 128 := by
  rw [show 16 = (2:ℕ)^4 by decide,period,Nat.primeFactors_prime_pow (by decide : 4 ≠ 0) Nat.prime_two,
    Finset.prod_singleton,threshold,Nat.factorization_pow_self Nat.prime_two]
  decide

theorem ternary : Amplifies 16 3 1 4 := by
  intro s hs
  rw [period16] at hs
  have div : s ∣ 2^7 := (Nat.mem_divisors.mp hs).1
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  subst s
  by_cases sm : i≤6
  · have lo : tau 16 (2^i) ≤ 24 :=
      (mono_height (by decide : 1<16) (by positivity) (pow_dvd_pow _ sm)).trans BinaryBudget.rect16
    apply Transfer.product 16 (2^i) 1 2 2 (by decide) (by decide) (by positivity) _ _ base3
    · exact (show Nat.Coprime 16 3 by decide).mul_left ((show Nat.Coprime 2 3 by decide).pow_left i)
    exact lo.trans (by decide)
  rw [show i=7 by omega]
  refine le_antisymm (amplify_bound (p:=3) (by decide) (by decide : 0<16)
    (by decide : 0<2^7) (by decide) 1 4) ?_
  exact (Nat.mul_le_mul_left 3 (tau_bound 16 128)).trans
    ((le_tau (by decide) cap3456).trans (mono_height (by decide) (by decide) (by decide)))

theorem span48 : (exactFormula 48).factorization 2=8 ∧
    3≤(exactFormula 48).factorization 3 ∧ (exactFormula 48).factorization 3≤4 := by
  have hm : 1<48 := by decide
  obtain ⟨per,least⟩ := formula_period _ hm
  have low := BinaryThree.Test16.width48_lower ((setPeriod_iff hm).mpr per.1)
  have lo2 : 8 ≤ (exactFormula 48).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization per.1.1.ne').mp ((by decide : 2^8∣6912).trans low)
  have lo3 : 3 ≤ (exactFormula 48).factorization 3 :=
    ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization per.1.1.ne').mp
      ((by decide : 3^3∣6912).trans low)
  have up2 := (amplification_iff (r:=3) Nat.prime_two (by decide) (by decide : 0<4)
    (by decide) hm per.1 least).mp (double 4 (by decide))
  have up3 := (amplification_iff (r:=16) (p:=3) (by decide) (by decide) Nat.one_pos
    (by decide) hm per.1 least).mp ternary
  exact ⟨le_antisymm up2 lo2,lo3,up3⟩

private theorem combine (g : ℕ → ℕ) {S : Finset ℕ}
    (hs : S = {2,3}) (h2 : g 2 = 8) : (∏ q ∈ S, q^g q) = 256*3^(g 3) := by
  rw [hs,Finset.prod_pair (by decide),h2,show (2:ℕ)^8=256 by decide]

theorem computed : exactFormula 48=256*3^((exactFormula 48).factorization 3) := by
  obtain ⟨per,least⟩ := formula_period 48 (by decide)
  have size : 1<48 := by decide
  have facts : Nat.primeFactors 48 = {2,3} := by
    change Nat.primeFactors (2^4*3) = _
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide : 4 ≠ 0) Nat.prime_two,
      (show Nat.Prime 3 by decide).primeFactors]
    simp
  have h2 := exponent_eq size per.1 least (by rw [facts];simp : 2 ∈ Nat.primeFactors 48)
  have h3 := exponent_eq size per.1 least (by rw [facts];simp : 3 ∈ Nat.primeFactors 48)
  rw [← h3]
  exact combine (exponent 48) facts (h2.trans span48.1)

theorem choices48 : exactFormula 48=6912 ∨ exactFormula 48=20736 := by
  obtain ⟨_,x,y⟩ := span48
  have e : (exactFormula 48).factorization 3=3 ∨ (exactFormula 48).factorization 3=4 := by omega
  have f := computed
  rcases e with e|e <;> rw [e] at f
  · exact Or.inl f
  exact Or.inr f

theorem classify48 : exactFormula 48=6912 ↔ Amplifies 16 3 1 3 := by
  have hm : 1<48 := by decide
  obtain ⟨per,least⟩ := formula_period 48 hm
  rw [amplification_iff (r:=16) (p:=3) (by decide) (by decide) Nat.one_pos
    (by decide) hm per.1 least]
  constructor
  · intro eq
    rw [eq,show 6912=256*3^3 by decide,Nat.factorization_mul (by decide) (by decide),add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣256),
      Nat.factorization_pow_self (by decide : Nat.Prime 3),zero_add]
  intro le
  have f := computed
  rw [le_antisymm le span48.2.1] at f
  exact f

#print axioms ternary
#print axioms span48
#print axioms choices48
#print axioms classify48
end Torus.BinaryLift
