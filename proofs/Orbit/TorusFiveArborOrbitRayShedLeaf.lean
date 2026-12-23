import TorusFiveArborOrbitRayShedPay
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem leaf_price (big:17≤q) (xy:x≠y)
    (R:∀i∈live F x P,F.Here i x b P.val)
    (S:∀i∈live F y P,F.Here i y b P.val):paid F x y P:=by
  by_cases L:q<(live F x P).card+(live F y P).card
  · by_cases A:Still F x P
    · by_cases B:Still F y P
      · exact fixed_bill big xy A B
      exact (swap F).mpr (moving_bill big xy.symm (by omega) B S)
    exact moving_bill big xy L A R
  exact basic big (le_of_not_gt L) (Nat.add_le_add (base xy) (base xy.symm))

end
end Torus.Duplex.Ridge.Peel
