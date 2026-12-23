import TorusFiveArborOrbitRayEdge
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem prime19699 : Nat.Prime 19699:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 141, 2 ≤ i.val → ¬ i.val ∣ 19699:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem height19699 : tau 59097 1163206251=59075:=by
  have H:=Trit.exact_edge (b:=9) prime19699 (Or.inr (by decide)) (by decide)
  exact H

theorem peak19699 :
    IsLeast {T:ℕ|0<T ∧ PeakPeriod 19699 T} 5804752896:=by
  have W:=west_bound 19699
  have V:=(middle (p:=19699) (b:=9) (by decide) (by decide)).2
  have C:=corner prime19699 (by decide) (by omega)
  have Y:=peak_least prime19699 (by decide)
  rwa [peak,ite_eq_left C,show baseHeight 19699=5804752896 by decide] at Y

theorem width118194 :
    IsLeast {L|SetPeriod 118194 L} 4505075699898580992 ∧
      ∀L,SetPeriod 118194 L → 4505075699898580992∣L:=by
  have H:=edge_least (b:=9) prime19699 (by decide) (Or.inr (by decide))
    (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [show baseHeight 19699*2*19699^2=4505075699898580992 by decide] at H
  exact H
end Torus.Duplex.Partial
