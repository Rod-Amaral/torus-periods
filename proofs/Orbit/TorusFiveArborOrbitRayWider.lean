import TorusFiveArborOrbitRayLinearLeast
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near

set_option maxRecDepth 29000
set_option maxHeartbeats 14000000

theorem prime19709 : Nat.Prime 19709:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 141, 2 ≤ i.val → ¬ i.val ∣ 19709:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem outside_edge : ¬273*shortage 9 19709+414≤19709:=by decide

theorem width118254 :
    IsLeast {L|SetPeriod 118254 L} 4509650773941092352 ∧
      ∀L,SetPeriod 118254 L → 4509650773941092352∣L:=by
  have H:=linear_least (b:=9) prime19709 (by decide)
    (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [show baseHeight 19709*2*19709^2=4509650773941092352 by decide] at H
  exact H
end Torus.Duplex.Partial
