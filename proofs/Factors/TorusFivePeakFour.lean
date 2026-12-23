import TorusFivePeakSlots
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem four_of_slots (odd:2<p) (ne:p≠5) (no : ¬∃ z, FitsSlots p 4 4 z) :
    exactFormula (p^4) = p^10 := by
  have b : heightIndex p 2=5 := by
    rw [heightIndex,formula_odd_square p (prime p) odd, (prime p).factorization_pow]
    simp
  have g := two_step (a:=2) (by decide) odd ne
  have k := slot_lower (by decide : 0<4) no
  rw [power_index (prime p) (by decide : 0<4)]
  congr 1
  change heightIndex p 4 ≤ heightIndex p 2+5 at g
  omega

theorem width81_of_slots (no : ¬∃ z, FitsSlots 3 4 4 z) :
    IsLeast {M | SetPeriod 81 M} 59049 ∧ ∀ M, SetPeriod 81 M → 59049 ∣ M := by
  have e := four_of_slots (p:=3) (by decide : 2<3) (by decide) no
  rw [show (3:ℕ)^4=81 by decide,show (3:ℕ)^10=59049 by decide] at e
  rw [←e]
  exact all_widths 81 (by decide)

#print axioms width81_of_slots
end Torus.Pencil
