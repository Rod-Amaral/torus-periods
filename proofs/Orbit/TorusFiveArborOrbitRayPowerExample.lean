import TorusFiveArborOrbitRayPowerPeak
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem prime83537:Nat.Prime 83537:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 291, 2 ≤ i.val → ¬ i.val ∣ 83537:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem peak2840258:IsLeast {T:ℕ|0<T ∧ CrestPeriod 17 83537 T} 3163759443968:=by
  have H:=power_peak_least (b:=4) (q:=17) prime83537 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show 2^(Nat.clog 2 (83537+1))*17^(4+2)=3163759443968 by decide] at H
  exact H

theorem width2840258 :
    IsLeast {M|SetPeriod 2840258 M} 353249199743949521027072 ∧
    ∀M, SetPeriod 2840258 M → 353249199743949521027072∣M:=by
  have D:separation 17 83537 (missed 17 83537 4):=by unfold separation;decide
  have Z:failAt 17 83537 20 4:=by unfold failAt;decide
  have H:=power_least prime83537 (by decide) (by decide) (by decide) (by decide)
    (by decide) D Z (by decide) (by decide)
  rw [show 83537^2*(2^(20+1)*17^(4+2))=353249199743949521027072 by decide] at H
  exact H

theorem prime130337:Nat.Prime 130337:=by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
  have H : ∀ i:Fin 363, 2 ≤ i.val → ¬ i.val ∣ 130337:=by decide
  intro m h l
  exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h

theorem peak4952806:IsLeast {T:ℕ|0<T ∧ CrestPeriod 19 130337 T} 6166397714432:=by
  have H:=power_peak_least (b:=4) (q:=19) prime130337 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [show 2^(Nat.clog 2 (130337+1))*19^(4+2)=6166397714432 by decide] at H
  exact H

theorem width4952806 :
    IsLeast {M|SetPeriod 4952806 M} 3352099886504363589369856 ∧
    ∀M, SetPeriod 4952806 M → 3352099886504363589369856∣M:=by
  have D:separation 19 130337 (missed 19 130337 4):=by unfold separation;decide
  have Z:failAt 19 130337 21 4:=by unfold failAt;decide
  have H:=power_least prime130337 (by decide) (by decide) (by decide) (by decide)
    (by decide) D Z (by decide) (by decide)
  rw [show 130337^2*(2^(21+1)*19^(4+2))=3352099886504363589369856 by decide] at H
  exact H


end Torus.Duplex.Ridge.Palette
