import TorusFiveAxleForce
import TorusFiveBinaryFamily
import TorusFiveTwentyFourExact
import TorusFiveTwelveExact
import TorusFiveSixFinal

namespace Torus.BinaryThree
open Pencil
variable {a L:ℕ}

theorem excludes (a:ℕ) : ¬Transversal (a+3) := by
  intro g
  obtain ⟨z,h,b⟩:=g.critical (by omega)
  exact h.first_changes b

theorem no_joint (ha:0<a) :
    ¬HasCap (2^a*3) (2^(2*a-1)*9) (2*(2^a*3)) := by
  rcases (show a=1 ∨ a=2 ∨ a=3 ∨ ∃ b,a=b+4 by
    by_cases q:a≤3
    · omega
    exact .inr (.inr (.inr ⟨a-4,by omega⟩))) with rfl|rfl|rfl|⟨b,rfl⟩
  · exact BinaryCases.Six.no18
  · exact Twelve.no72
  · exact TwentyFour.no288
  rw [show 2*(b+4)-1=b+3+1+(b+3) by omega]
  exact fun h => excludes b (obstruction (n:=b+3) (by omega) h)

theorem period_divisor (ha:0<a) (per:SetPeriod (2^a*3) L) :
    2^(2*a)*27 ∣ L := by
  rcases (show a=1 ∨ a=2 ∨ a=3 ∨ ∃ b,a=b+4 by
    by_cases q:a≤3
    · omega
    exact .inr (.inr (.inr ⟨a-4,by omega⟩))) with rfl|rfl|rfl|⟨b,rfl⟩
  · exact (BinaryCases.Six.width6_iff.mp per).2
  · exact (Twelve.width12_iff.mp per).2
  · exact (TwentyFour.width24_iff.mp per).2
  exact obstruction_period (by omega) (excludes b) per

theorem factor_two (ha:0<a) :
    (exactFormula (2^a*3)).factorization 2 = 2*a ∧
    3≤(exactFormula (2^a*3)).factorization 3 := by
  have hm : 1<2^a*3 := by have := Nat.two_pow_pos a;omega
  obtain ⟨per,least⟩ := formula_period _ hm
  have d := period_divisor ha ((setPeriod_iff hm).mpr per.1)
  have e := (Nat.prime_two.pow_dvd_iff_le_factorization per.1.1.ne').mp
    ((dvd_mul_right _ _).trans d : 2^(2*a) ∣ _)
  have u := BinaryLift.range a ha
  rw [mul_comm] at u
  refine ⟨by omega, ((show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization per.1.1.ne').mp ?_⟩
  exact (dvd_mul_left 27 _).trans d

#print axioms excludes
#print axioms no_joint
#print axioms period_divisor
#print axioms factor_two
end Torus.BinaryThree
