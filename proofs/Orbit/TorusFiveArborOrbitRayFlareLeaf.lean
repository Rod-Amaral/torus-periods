import TorusFiveArborOrbitRayFlarePay
namespace Torus.Duplex.Ridge.Flare
open Halo (stash stash_base price pays swap more combine single blocked frequency cadence cushion crosses window_sizes)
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


theorem leaf_price (G:Budget q R) (xy:x≠y)
    (L:∀i∈live F x P,F.Here i x b P.val)
    (S:∀i∈live F y P,F.Here i y b P.val):pays F x y P R:=by
  by_cases C:q<(live F x P).card+(live F y P).card
  · by_cases A:Still F x P
    · by_cases B:Still F y P
      · exact fixed_bill G G.big xy A B
      exact (Halo.swap F).mpr (moving_bill G G.big xy.symm (by omega) B S)
    exact moving_bill G G.big xy C A L
  apply basic G.big G.lt (by omega)
  exact Nat.add_le_add (Nat.add_le_add (stash_base xy) (stash_base xy.symm))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_of_not_gt C)))

end
end Torus.Duplex.Ridge.Flare
