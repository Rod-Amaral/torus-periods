import TorusFiveArborOrbitRayCairnPay
namespace Torus.Duplex.Ridge.Cairn
open Gale (Rise Visit clean)
open Halo (price)
open Flare (basic short fixed double)
open Halo (block in_block)
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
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

theorem leaf_price (G:Allow q R) (xy:x≠y)
    (L:∀i∈live F x P,F.Here i x b P.val)
    (S:∀i∈live F y P,F.Here i y b P.val):pays F x y P R:=by
  by_cases C:q<(live F x P).card+(live F y P).card
  · by_cases A:Still F x P
    · by_cases B:Still F y P
      · exact fixed_bill G G.old xy A B
      exact (swap F).mpr (moving_bill G G.old xy.symm (by omega) B S)
    exact moving_bill G G.old xy C A L
  apply Flare.basic G.old G.lt (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Cairn.base xy) (Cairn.base xy.symm))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_of_not_gt C)))

end
end Torus.Duplex.Ridge.Cairn
