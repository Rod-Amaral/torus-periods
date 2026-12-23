import TorusFiveArborOrbitRayApexGain
namespace Torus.Duplex.Ridge.Apex
open Halo (price)
open Crest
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


theorem price (G:Flare.Gains q h n s) (Q:100000≤q) (M:2*R+8+6*Flare.loss h n s≤3*q):
    Flare.Budget q R:=by
  refine ⟨G.big,by omega,?_,?_⟩
  · intro a b t F x y P i S
    have :=Gale.single G S
    omega
  intro a b t F x y P i j S H
  have C:Pair F x y P i j:=⟨S,Q,H⟩
  have :=exchange C
  omega

end
end Torus.Duplex.Ridge.Apex
