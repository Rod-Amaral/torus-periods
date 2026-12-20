import TorusFiveDigitWidth
import TorusFiveDigitP17
import TorusFiveDigitH17
import TorusFiveDigitP19
import TorusFiveDigitH19

/-! The finite list of primes below the general intersection bound. -/
namespace Torus.BinaryCases
open Rigid

theorem width34 : exactFormula 34 = 9248 :=
  width32 (p:=17) (by decide) (by decide) (by decide) doneP17 doneH17

theorem width38 : exactFormula 38 = 11552 :=
  width32 (p:=19) (by decide) (by decide) (by decide) doneP19 doneH19

theorem small_primes : ∀ i : Fin 29, i.val.Prime →
    i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨
    i.val=17 ∨ i.val=19 ∨ i.val=23 := by decide +kernel

end Torus.BinaryCases

namespace Torus
open BinaryCases

/-- Least period at width twice a prime, including the even prime. -/
def twicePeriod (p : ℕ) :=
  if p = 3 then 108 else
  (if p ≤ 5 then 2 else if p ≤ 7 then 4 else if p ≤ 13 then 8 else 2^Nat.clog 2 (p+1))*p^2

theorem twice_of_46 (w : exactFormula 46 = 16928) {p : ℕ} (hp : p.Prime) :
    exactFormula (2*p) = twicePeriod p := by
  by_cases big : 29 ≤ p
  · have e := formula_two_primes 2 p Nat.prime_two hp (Or.inl ⟨rfl,big⟩)
    simpa [twicePeriod,show p ≠ 3 by omega,show ¬ p ≤ 5 by omega,show ¬ p ≤ 7 by omega,
      show ¬ p ≤ 13 by omega] using e
  have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 :=
    small_primes ⟨p,by omega⟩ hp
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact formula_binary 2 (by decide)
  · exact Six.width6
  · exact width10
  · exact width14
  · exact width22
  · exact width26
  · exact width34
  · exact width38
  exact w

#print axioms BinaryCases.width34
#print axioms BinaryCases.width38
#print axioms twice_of_46
end Torus
