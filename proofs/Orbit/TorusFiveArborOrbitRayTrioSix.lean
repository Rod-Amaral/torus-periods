import TorusFiveArborOrbitRayTrioExact
namespace Torus.Duplex.Trio
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]

open Torus.High Ridge Ridge.Palette
variable {K N M y x h g:ℕ}



local instance:Fact (Nat.Prime 59):=⟨by decide⟩
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def sixPoints:Finset (ZMod 59):={0,18,54,43,24,5}

def sixValues (u:ZMod 59):ZMod 59:=
  if u=0 then 1 else if u=18 then 58 else if u=54 then 44 else if u=43 then 46 else if u=24 then 11 else 30

def sixColour (u:ZMod 59):Triad.C:=
  if u∈({0,2,5,10,13,14,15,17,18,19,20,22,24,25,28,41,43,54}:Finset (ZMod 59)) then 1
  else if u∈({6,7,16,21,23,27,30,31,34,35,37,38,39,40,44,46,48,58}:Finset (ZMod 59)) then 2
  else 0

def other (u v:ZMod 59):ZMod 59:=(u*v-sixValues u)/(v-u)

theorem shadeRule:
    ∀u∈sixPoints,∀v:ZMod 59,v≠u → v≠other u v → sixColour v≠sixColour (other u v):=by
  decide +kernel

theorem sixChord (u:ZMod 59) (I:u∈sixPoints) (v w:ZMod 59) (D:v≠w)
    (H:(w-v)*(sixValues u-v^2)=(w^2-v^2)*(u-v)):sixColour v≠sixColour w:=by
  have E:sixValues u=(v+w)*u-v*w:=by
    apply mul_right_cancel₀ (sub_ne_zero.mpr D.symm)
    linear_combination H
  have N:v≠u:=by
    intro W
    subst v
    exact (by decide +kernel:∀u∈sixPoints,sixValues u≠u^2) _ I (by rw [E];ring)
  have V:w=other u v:=by
    unfold other
    rw [eq_div_iff (sub_ne_zero.mpr N),E]
    ring
  subst w
  exact shadeRule _ I _ N D

@[instance_reducible] def six:Triad.Scheme 59 where
  odd:=by decide
  hot:=sixPoints
  tip:=sixValues
  colour:=sixColour
  valid:=by decide +kernel
  one:=by decide +kernel
  avoid:=by decide +kernel
  cap:=by decide +kernel
  chord:=sixChord

theorem six_card:six.hot.card=6:=by decide +kernel

theorem least59 (F:SeamData 59 p a b)
    (I:59*(p+1)≤2^(a+1)+(58*(59^b-(p+1))+6*((59^b-(p+1))/58))):
    IsLeast {r|SetPeriod (2*59*p) r} (p^2*(2^(a+1)*59^(b+2))) ∧
    ∀r,SetPeriod (2*59*p) r → p^2*(2^(a+1)*59^(b+2))∣r:=
  least six six_card F I

end Torus.Duplex.Trio
