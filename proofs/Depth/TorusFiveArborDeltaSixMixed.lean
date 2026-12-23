import TorusFiveArborAnchorPairEight
import TorusFiveArborPairTimes
import TorusFiveArborChainCost
namespace Torus.Pencil.Arbor.Depth.DeltaSix
open Torus.Tree Torus.Pencil.Fuse.Arbor
variable {a b k n q : ℕ} {z : ℕ → ℤ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem mixed (P:q.Prime) (Q:1458<q) :
    exactFormula (729*q) = exactFormula 729 * 3^(Nat.clog 3 (q+1)-1)*q^2 := by
  have B:12*3+4≤q:=by omega
  rw [show 729=(3:ℕ)^6 by decide]
  exact Torus.Linear.formula (prime 3) (by decide:0<6) P (.inr B) Q

theorem mixed_period (P:q.Prime) (Q:1458<q) :
    SetPeriod (729*q) n ↔ 0<n ∧ exactFormula 729 * 3^(Nat.clog 3 (q+1)-1)*q^2 ∣ n := by
  rw [period_iff_formula_dvd (by omega:1<729*q),mixed P Q]

theorem examplePrime : Nat.Prime 1459 := by decide

theorem exampleSize :
    exactFormula 1063611 = exactFormula 729 * 3^6*1459^2 := by
  have H:=mixed examplePrime (by decide)
  rw [show Nat.clog 3 (1459+1)-1=6 by decide] at H
  exact H

end Torus.Pencil.Arbor.Depth.DeltaSix
