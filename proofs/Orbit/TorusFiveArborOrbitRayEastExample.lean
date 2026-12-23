import TorusFiveArborOrbitRayEastChoices
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near

set_option maxRecDepth 29000
set_option maxHeartbeats 14000000

theorem prime16411 : Nat.Prime 16411:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 129, 2 ≤ i.val → ¬ i.val ∣ 16411:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem peak16411 :
    IsLeast {T:ℕ|0<T ∧ PeakPeriod 16411 T} 1934917632:=by
  have E:=corner prime16411 (by decide) (by decide)
  have Y:=peak_least prime16411 (by decide)
  rwa [peak,ite_eq_left E,show baseHeight 16411=1934917632 by decide] at Y

theorem width98466_three : (exactFormula 98466).factorization 3=11:=by
  have H:=east_exponent (a:=14) prime16411 (by decide) (by decide)
    (Or.inl (by decide)) (by decide)
  rw [show mid 16411+2=11 by decide] at H
  exact H

theorem width98466_options :
    exactFormula 98466=1563341396128137216 ∨ exactFormula 98466=3126682792256274432:=by
  have H:=east_choices (a:=14) prime16411 (by decide) (by decide)
    (Or.inl (by decide)) (by decide)
  rw [show baseHeight 16411*3*16411^2=1563341396128137216 by decide,
    show baseHeight 16411*6*16411^2=3126682792256274432 by decide] at H
  exact H

end Torus.Duplex.Partial
