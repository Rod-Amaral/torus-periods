import TorusFiveArborOrbitRayLinearEdge
namespace Torus.Duplex.Partial
open Digits Ovals Finset Near

set_option maxRecDepth 29000
set_option maxHeartbeats 14000000

theorem prime4783279 : Nat.Prime 4783279:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 2188, 2 ≤ i.val → ¬ i.val ∣ 4783279:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem outside_compact :
    ¬OrbitRay.cutoff (shortage 14 4783279/6+1)+shortage 14 4783279/6<4783279+1:=by decide

theorem width28699674 :
    IsLeast {L|SetPeriod 28699674 L} 16523855859450429417745022976 ∧
      ∀L,SetPeriod 28699674 L → 16523855859450429417745022976∣L:=by
  have H:=closed_edge (b:=14) prime4783279 (by decide)
    (by decide) (by decide) (by decide) (Or.inl (by decide))
  rw [show baseHeight 4783279*2*4783279^2=16523855859450429417745022976 by decide] at H
  exact H
end Torus.Duplex.Partial
