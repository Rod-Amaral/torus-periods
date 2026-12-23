import TorusFiveArborOrbitRayLoomMany
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}


local instance:Fact (Nat.Prime 17):=⟨by decide⟩

def fourPoints:Finset (ZMod 17):={0,1,2,9}

def fourValues (u:ZMod 17):ZMod 17:=
  if u=0 then 1 else if u=1 then 0 else if u=2 then 3 else 4

def fourColour (u:ZMod 17):B:=
  if u∈({0,1,2,3,4,5,6,9,12,13}:Finset (ZMod 17)) then 1 else 0

@[instance_reducible] def quad:Scheme 17 where
  odd:=by decide
  hot:=fourPoints
  tip:=fourValues
  colour:=fourColour
  one:=by decide +kernel
  avoid:=by decide +kernel
  cap:=by decide +kernel
  chord:=by decide +kernel

theorem quad_card:quad.hot.card=4:=by decide +kernel

theorem four (F:SeamData 17 p a b)
    (I:17*(p+1)≤2^(a+1)+259*((17^b-(p+1))/16)):
    exactFormula (2*17*p)=p^2*(2^(a+1)*17^(b+2)):=by
  apply Scheme.enough quad (by rw [quad_card];decide) F (Nat.mul_div_le _ _)
  rw [quad_card]
  exact I

end Torus.Duplex.Loom
