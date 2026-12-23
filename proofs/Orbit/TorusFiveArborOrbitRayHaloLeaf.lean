import TorusFiveArborOrbitRayHaloPay
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


theorem leaf_price (G:Gains q R h n s) (xy:x≠y)
    (L:∀i∈live F x P,F.Here i x b P.val)
    (S:∀i∈live F y P,F.Here i y b P.val):pays F x y P R:=by
  by_cases C:q<(live F x P).card+(live F y P).card
  · by_cases A:Still F x P
    · by_cases B:Still F y P
      · exact fixed_bill G G.big xy A B
      exact (swap F).mpr (moving_bill G G.big xy.symm (by omega) B S)
    exact moving_bill G G.big xy C A L
  apply basic G.lt (by omega)
  exact (Nat.mul_le_mul_left (2*q) (le_of_not_gt C)).trans (Nat.le_add_left _ _)

end
end Torus.Duplex.Ridge.Halo
