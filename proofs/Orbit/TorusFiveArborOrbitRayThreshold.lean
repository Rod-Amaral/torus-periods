import TorusFiveArborOrbitRayEdgeFit
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem prime531547 : Nat.Prime 531547:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 730, 2 ≤ i.val → ¬ i.val ∣ 531547:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem outside_previous : ¬ArcRoom 6 531547 (shortage 12 531547):=by
  unfold ArcRoom
  decide

theorem peak531547 :
    IsLeast {T:ℕ|0<T ∧ PeakPeriod 531547 T} 5015306502144:=by
  have W:=west_bound 531547
  have V:=(middle (p:=531547) (b:=12) (by decide) (by decide)).2
  have C:=corner prime531547 (by decide) (by omega)
  have Y:=peak_least prime531547 (by decide)
  rwa [peak,ite_eq_left C,show baseHeight 531547=5015306502144 by decide] at Y

theorem width3189282 :
    IsLeast {L|SetPeriod 3189282 L} 2834071598074508127240192 ∧
      ∀L,SetPeriod 3189282 L → 2834071598074508127240192∣L:=by
  have H:=fit_least (b:=12) prime531547 (by decide) (Or.inr (compact _ (by decide)))
    (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [show baseHeight 531547*2*531547^2=2834071598074508127240192 by decide] at H
  exact H
end Torus.Duplex.Partial
